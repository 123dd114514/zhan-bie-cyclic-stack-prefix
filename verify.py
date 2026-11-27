"""Exact small-n cross-check, not a proof for arbitrary n. Python 3.8+, no packages.
Run python verify.py (through n=9), or python verify.py --max-n 10.
"""
import argparse, itertools, json, math

def step_map(perm):
    stack=[]; out=[]
    for x in perm:
        while len(stack)>1:
            a,b=stack[-1],stack[-2]
            if not (x<a<b or b<x<a or a<b<x): break
            out.append(stack.pop())
        stack.append(x)
    return tuple(out+stack[::-1])

def reference(perm):
    # Reimplement by ranks, inspecting ALL consecutive triples of the prospective stack.
    # A previously admissible stack means that only its newly created triple can fail.
    stack=[]; out=[]
    for x in perm:
        while True:
            trial=[x]+stack
            forbidden=False
            for triple in zip(trial,trial[1:],trial[2:]):
                rank=tuple(sorted(triple).index(v)+1 for v in triple)
                if rank in ((1,2,3),(2,3,1),(3,1,2)): forbidden=True; break
            if not forbidden: stack=trial; break
            out.append(stack.pop(0))
    return tuple(out+stack)

def prefix(out):
    return next((i for i,x in enumerate(out) if x!=i+1),len(out))

def target(n):
    m=n//2
    return tuple(range(1,m+1))+tuple(range(n,m,-1))

def witness(n):
    m=n//2
    return tuple(x for i in range(1,m+1) for x in (m+i,i))+((n,) if n%2 else ())

def main():
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--max-n',type=int,default=9)
    args=p.parse_args()
    if not 1<=args.max_n<=11: p.error('Choose 1 through 11 (factorial runtime).')
    assert step_map((3,1,2,4))==reference((3,1,2,4))==(4,2,1,3)
    results=[]
    for n in range(1,args.max_n+1):
        best=-1; winners=set(); count=0
        for perm in itertools.permutations(range(1,n+1)):
            count+=1; out=step_map(perm)
            if n<=7: assert out==reference(perm)
            length=prefix(out)
            if length>best: best=length; winners={out}
            elif length==best: winners.add(out)
        assert count==math.factorial(n) and winners=={target(n)} and best==(n if n<=2 else n//2)
        assert step_map(witness(n))==target(n)
        results.append(dict(n=n,inputs=count,best_prefix=best,number_of_winning_outputs=len(winners),unique_output=list(target(n))))
    print(json.dumps({'checks':'all permutations; reference (all triples) through n=7; source Figure 3', 'rows':results},indent=2))
if __name__=='__main__': main()
