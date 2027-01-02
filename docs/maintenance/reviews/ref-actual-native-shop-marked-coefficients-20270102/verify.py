from fractions import Fraction as F
from itertools import combinations
from random import Random
r=Random(904)
def prod(xs):
    z=F(1)
    for x in xs:z*=x
    return z
def subsets(s):
    return [frozenset(a) for k in range(len(s)+1) for a in combinations(s,k)]
checks=0
for _ in range(300):
    V=frozenset(range(4)); roots=r.randrange(4)
    selected=[]
    for j in range(r.randrange(1,6)):
        support=frozenset(r.sample(list(V),r.randrange(1,4)))
        val=F(r.randrange(-2,3),3)
        d=F(r.randrange(-2,3),5) if roots in support else F(0)
        selected.append((support,val,d))
    X=frozenset().union(*(x for x,_,_ in selected))
    vals=[z for _,z,_ in selected]
    dvals=[z for _,_,z in selected]
    derivative=sum(d*prod(vals[:i]+vals[i+1:]) for i,d in enumerate(dvals))
    # first coefficient via exact affine products in truncated polynomial ring
    a,b=F(1),F(0)
    for _,v,d in selected:a,b=a*v,a*d+b*v
    assert b==derivative
    # restriction on support and connected triangular inversion (subset model)
    temps={S:derivative if X<=S else F(0) for S in subsets(V)}
    inv={}
    for S in sorted(temps,key=len):
        inv[S]=temps[S]-sum(t for T,t in inv.items() if T<S)
        if roots not in S:assert inv[S]==0
    checks+=1
print("PASS",checks,"exact selected one-factor derivative and triangular support-inversion diagnostic models")
