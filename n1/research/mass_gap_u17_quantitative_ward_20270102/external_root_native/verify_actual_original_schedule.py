"""Deterministic finite schedule arithmetic and literal adjacency tests.
Not the original native theorem replay or actual physical fit."""
from fractions import Fraction as F
import random, math
rng=random.Random(20270102)
for _ in range(600):
    jmax=rng.randrange(4,15)
    caps=[[F(rng.randrange(-40,41),11) for k in range(jmax+1)] for j in range(jmax+1)]
    C=1+sum(abs(a) for r in caps for a in r)
    Kt=F(rng.randrange(1,5)); delta=F(rng.randrange(1,4),9)
    L0=int(1+8*Kt*C/delta)+1
    n=rng.randrange(1,25)
    L=2*(n+L0+1)+1
    assert L%2==1 and L>=3 and L>=L0
    for j in range(4,jmax+1):
        for k in range(max(4,j-1),j+1):
            assert caps[j][k]*Kt/(L*L)<delta/8
    stage=jmax; rows=[]
    for d in range(40):
        nxt=stage-1 if stage>4 and rng.randrange(3)==0 else stage
        # Original shared input/output row base is computed once per index.
        sigma=lambda x: F(x*x+1,3)
        cd=lambda x: F(x+1,7)
        root=lambda x:(F(x,9),F(x+2,5))
        old=(sigma(stage),cd(stage),root(stage),sigma(nxt),cd(nxt),root(nxt))
        if rows:assert rows[-1][3:]==old[:3]
        rows.append(old)
        assert 4<=nxt<=stage<=nxt+1 and stage<=jmax
        stage=nxt
for eta in [.1,.3,1,2]:
    t=math.exp(-eta)
    exact=((1+t)/(1-t))**4
    finite=(sum(math.exp(-eta*abs(q)) for q in range(-200,201)))**4
    assert abs(exact-finite)/exact<1e-8
print('PASS 600 exact common-L plateau and 24000 literal adjacent history steps; four lift-shell sums')
