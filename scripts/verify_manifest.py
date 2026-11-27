"""Verify the published proof and evidence hashes. Run from the repository root."""
from pathlib import Path
import hashlib
import json
root = Path(__file__).resolve().parents[1]
manifest = json.loads((root / 'evidence/published-sha256.json').read_text(encoding='utf-8'))
for name, expected in manifest.items():
    actual = hashlib.sha256((root / name).read_bytes()).hexdigest()
    if actual != expected:
        raise SystemExit('Hash mismatch: ' + name)
print(f'PASS: {len(manifest)} published source/evidence hashes agree.')
