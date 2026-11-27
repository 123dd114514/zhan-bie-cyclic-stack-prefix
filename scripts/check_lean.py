"""Run from formal/: lake env python3 ../scripts/check_lean.py.

Recompile every own source in dependency order, without reusing own cached oleans.
The mathematical dependencies supplied by the pinned Lake environment are used.
"""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess

root = Path.cwd().resolve()
if not (root / 'lean-toolchain').is_file():
    raise SystemExit('Run this checker from the formal/ Lake project directory.')
sources = list(root.glob('*.lean'))
for name in ('QueueAudit', 'FullQueue'):
    if (root / name).is_dir():
        sources.extend((root / name).rglob('*.lean'))
sources = sorted(sources)
modules = {str(p.relative_to(root).with_suffix('')).replace(os.sep, '.'): p for p in sources}

def code_only(text):
    """Remove nested Lean block comments, line comments, and string contents."""
    out, i, nesting, string = [], 0, 0, False
    while i < len(text):
        if nesting:
            if text.startswith('/-', i): nesting += 1; i += 2
            elif text.startswith('-/', i): nesting -= 1; i += 2; out.append(' ')
            else: out.append('\n' if text[i] == '\n' else ' '); i += 1
        elif string:
            if text[i] == '\\': i += 2
            elif text[i] == '"': string = False; i += 1; out.append(' ')
            else: out.append('\n' if text[i] == '\n' else ' '); i += 1
        elif text.startswith('/-', i): nesting = 1; i += 2; out.append(' ')
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        elif text[i] == '"': string = True; i += 1; out.append(' ')
        else: out.append(text[i]); i += 1
    return ''.join(out)

contents = {m: code_only(p.read_text(encoding='utf-8-sig')) for m, p in modules.items()}
for module, text in contents.items():
    bad = re.search(r'\b(sorry|admit|native_decide|axiom)\b', text)
    if bad:
        raise SystemExit(f'Forbidden proof token in {module}: {bad.group()}')

ordered, seen, active = [], set(), set()
def visit(module):
    if module in seen: return
    if module in active: raise SystemExit('Import cycle: ' + module)
    active.add(module)
    for line in contents[module].splitlines():
        match = re.match(r'\s*import\s+(.+)', line)
        if match:
            for dep in match.group(1).split():
                if dep in modules: visit(dep)
    active.remove(module); seen.add(module); ordered.append(module)
for module in modules:
    visit(module)

build = root / 'checked'
build.mkdir(exist_ok=True)
env = os.environ.copy()
old_paths = env.get('LEAN_PATH', '').split(os.pathsep)
own_cache = (root / '.lake/build/lib/lean').resolve()
paths = [str(build)] + [p for p in old_paths if p and Path(p).resolve() != own_cache and Path(p).resolve() != build]
env['LEAN_PATH'] = os.pathsep.join(paths)
version = subprocess.check_output(['lean', '--version'], text=True).strip()
print(version, flush=True)
pin = (root / 'lean-toolchain').read_text().strip().split(':')[-1].lstrip('v')
if f'version {pin}' not in version:
    raise SystemExit(f'Expected Lean {pin}, got {version}')
records = []
for number, module in enumerate(ordered, 1):
    source = modules[module]
    target = build / source.relative_to(root).with_suffix('.olean')
    target.parent.mkdir(parents=True, exist_ok=True)
    args = ['lean', '--trust=0']
    if pin == '4.31.0': args += ['-DwarningAsError=true']
    args += ['-o', str(target), str(source.relative_to(root))]
    print(f'[{number}/{len(ordered)}] compile {module}', flush=True)
    subprocess.run(args, env=env, check=True)
    records.append({'module': module, 'sha256': hashlib.sha256(source.read_bytes()).hexdigest(), 'compile_exit': 0})

if pin == '4.31.0':
    if not shutil.which('leanchecker'): raise SystemExit('Pinned leanchecker is required.')
    for module in ordered:
        print('Kernel replay: ' + module, flush=True)
        subprocess.run(['leanchecker', '-v', module], env=env, check=True)
        next(r for r in records if r['module'] == module)['replay_exit'] = 0

summary = {'lean': version, 'modules': records, 'own_source_count': len(sources), 'status': 'passed'}
(build / 'verification-summary.json').write_text(json.dumps(summary, indent=2) + '\n', encoding='utf-8')
print(f'PASS: {len(sources)} own Lean source files compiled from the published sources.', flush=True)
