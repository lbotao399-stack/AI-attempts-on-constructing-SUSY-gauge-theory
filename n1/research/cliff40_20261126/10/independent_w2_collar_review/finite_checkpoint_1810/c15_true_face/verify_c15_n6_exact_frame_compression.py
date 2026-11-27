from fractions import Fraction as F
from itertools import product
from math import factorial, prod
from collections import Counter
from pathlib import Path
from runpy import run_path
p=Path(__file__).resolve().parent
d=run_path(str(p/"verify_c15_n6_minimal_tag_cache_identity.py"))
route=d["route"]
R=21
roots=tuple(range(-R,R+1)); local=tuple(product(range(-4,5),repeat=4))
D=(2*R+1)**4*24
zero=(0,)*len(local)
def calls(center):
    delta=((0-center[0])%6,(1-center[1])%6,(0-center[2])%6,(0-center[3])%6)
    def phase(t):return (t-delta[0]+5)//6
    mult=Counter()
    for bits in product((0,1),repeat=3):
        before=tuple(j+1 for j,b in enumerate(bits) if b)
        after=tuple(j for j in (1,2,3) if j not in before)
        pass_after=prod(sum(t%6==delta[j] for t in roots) for j in after)
        all_after=len(roots)**len(after)
        m=factorial(len(before))*factorial(len(after))*len(roots)**len(before)
        mult[zero]+=len(roots)*m*(all_after-pass_after)
        gate0=all(delta[j]==0 for j in before)
        gate=tuple(all(x[j]%6==delta[j] for j in before) for x in local)
        fx=tuple(phase(x[0]) for x in local)
        for r0 in roots:
            shift=phase(r0)
            home=(phase(0)-shift)*gate0
            key=tuple((a-shift)*g-home for a,g in zip(fx,gate))
            mult[key]+=m*pass_after
    assert sum(mult.values())==D
    assert len(mult)<100
    # Independently use original periodic path walk, not the compressed formula,
    # checking representative roots/orders across matched/unmatched residues.
    for rr in ((0,0,0,0),(-21,-19,18,0),(3,1,0,0),(8,-17,0,12)):
        for order in ((0,1,2,3),(1,0,2,3),(1,2,3,0)):
            start=tuple(c+r for c,r in zip(center,rr))
            pre=route(start,center,order)
            sig=tuple(route(start,tuple(c+y for c,y in zip(center,x)),order)-pre for x in local)
            assert mult[sig]>0
    return sorted(v for v in mult.values() if v)
n=43**4;delta=F(1,512*n*n);eps=delta/10000
assert 16*R*2*eps<delta
out=Counter()
for ctr in product((0,3),repeat=4):
    vals=calls(ctr)
    out[len(vals)]+=1
    print(ctr,len(vals),min(vals),max(vals))
print("native compression histogram:",out)
