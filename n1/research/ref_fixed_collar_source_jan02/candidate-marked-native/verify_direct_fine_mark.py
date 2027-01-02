"""Rational cover check of exact raw forward/fine-clover affine zero reading."""
from fractions import Fraction as F
from itertools import combinations
from random import Random
rng=Random(262)
def path(root,steps,A,B):
    at=list(root); value=F(0); edges=set()
    for i,s in steps:
        if s==-1: at[i]-=1
        edges.add((tuple(at),i))
        value+=s*(B[i]+sum(A[i][j]*at[j] for j in range(4)))
        if s==1: at[i]+=1
    assert tuple(at)==root
    return value,edges
n=0
for _ in range(28):
    A=[[F(rng.randrange(-12,13),7) for j in range(4)] for i in range(4)]
    B=[F(rng.randrange(-7,8),5) for i in range(4)]
    root=tuple(2*rng.randrange(-10,11)+1 for i in range(4))
    for i,j in combinations(range(4),2):
        leaves=[((i,1),(j,1),(i,-1),(j,-1)),
                ((j,1),(i,-1),(j,-1),(i,1)),
                ((i,-1),(j,-1),(i,1),(j,1)),
                ((j,-1),(i,1),(j,1),(i,-1))]
        vals,edges=zip(*(path(root,w,A,B) for w in leaves))
        assert len(set.union(*edges))==12
        assert all(v==A[j][i]-A[i][j] for v in vals)
        assert vals[0]-sum(vals)/4==0
        n+=1
print(f"PASS {n} exact four-leaf affine readings and complete 12-edge support checks")
