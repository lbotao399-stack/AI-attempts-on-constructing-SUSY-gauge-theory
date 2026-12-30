"""Exact finite regressions for the actual read geometry and conditional
scalar cumulant algebra. The tiny correlated weight below is a mutation
example, not a replacement of the physical Wilson law."""
from fractions import Fraction as F
from itertools import product, combinations
checks=0
for n in range(1,9):
    S={(tuple((2*x[i]+1+(j==i))%(2*n) for i in range(4)),j)
       for x in product(range(n),repeat=4) for j in range(4)}
    for x in product(range(n),repeat=4):
        root=tuple(2*t+1 for t in x)
        for rho,sigma in product(range(4),repeat=2):
            if rho==sigma:continue
            xp=tuple((t+(i==rho))%(2*n) for i,t in enumerate(root))
            yp=tuple((t+(i==sigma))%(2*n) for i,t in enumerate(root))
            reads={(root,rho),(root,sigma),(xp,sigma),(yp,rho)}
            assert len(reads)==4
            assert reads.isdisjoint(S)
            checks+=1
print("actual oriented held-only plaquette stencils, N=1..8:",checks)

# Independent coordinates under unweighted law become correlated under
# a shared positive weight. A_q is always integrated on the same W.
R=list(product([0,1],repeat=2))
weights={r:(3 if r==(1,1) else 1) for r in R}
W=sum(weights.values())
def A(I):
    out=0
    for r in R:
        term=weights[r]
        for i in I:
            term*=r[i] if i<2 else 1
        out+=term
    return F(out)
def M(I):return A(I)/W
def partition(I):
    if not I:
        yield []
        return
    a,*tail=I
    for P in partition(tail):
        yield [(a,)]+P
        for i in range(len(P)):
            yield [P[j]+(a,) if j==i else P[j] for j in range(len(P))]
def K(I):
    import math
    if not I:return F(0)
    v=F(0)
    for p in partition(list(I)):
        k=len(p); val=F((-1)**(k-1)*math.factorial(k-1))
        for block in p:val*=M(block)
        v+=val
    return v
assert K([0,1])==M([0,1])-M([0])*M([1])!=0
print("disjoint raw-support, correlated positive-weight covariance =",K([0,1]))
assert K([0,2])==K([2,0])==K([0,1,2])==0
for m in range(1,6):
    for I in product([0,1,2],repeat=m):
        v=F(0)
        for p in partition(list(range(m))):
            val=F(1)
            for block in p: val*=K([I[j] for j in block])
            v+=val
        assert W*v==A(I)
print("constant-factor connected vanishing and full joint reassembly PASS")
