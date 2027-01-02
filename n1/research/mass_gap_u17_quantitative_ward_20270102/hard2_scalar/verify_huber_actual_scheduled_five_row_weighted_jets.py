# Exact true integer lift cutoff arithmetic and row/column residue counts.
import random
from itertools import product
rng=random.Random(20270102)
for _ in range(20000):
    L=rng.randrange(3,100,2); R=rng.randrange(0,10000)
    r=[rng.randrange(-(L-1)//2,(L-1)//2+1) for i in range(4)]
    z=[rng.randrange(-100,101) for i in range(4)]
    q=sum(map(abs,z)); p=sum(abs(L*x-y) for x,y in zip(z,r))
    assert sum(map(abs,r))<=2*L
    assert p<=L*q+2*L
    if p>R:assert L*q>R-2*L
# Actual mixed row one endpoint for fixed z and residue; full column L^4 actual residues.
for L in (3,5,7):
    M=5; N=L*M; z=(8,-6,2,5); dst=(0,1,4,2)
    rset=list(product(range(-(L-1)//2,(L-1)//2+1),repeat=4))
    srcpar=tuple((b-x)%M for b,x in zip(dst,z))
    sources={tuple((L*y+r)%N for y,r in zip(srcpar,rr)) for rr in rset}
    assert len(sources)==L**4
    for x in sources:
        y=tuple(((t+(L-1)//2)%N)//L for t in x)
        assert tuple((a+b)%M for a,b in zip(y,z))==dst
print('PASS 20000 exact mixed-cut length checks and full periodic residue column counts L=3,5,7')
