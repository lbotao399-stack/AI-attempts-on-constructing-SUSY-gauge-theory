from fractions import Fraction as F
from itertools import product
from random import Random
import sympy as S
rng=Random(208)
# Entrywise finite harmonic inverse algebra (proxy, no physical model simulation)
matrix_controls=0
for n in range(3,12):
    H=S.eye(n)
    for i in range(n-1):
        a=S.Rational(rng.randrange(1,4),10)
        H[i,i]+=a; H[i+1,i+1]+=a; H[i,i+1]-=a; H[i+1,i]-=a
    A=H.inv()
    for i,j in product(range(n),repeat=2):
        assert abs(A[i,j])<=S.Rational(4,3)*S.Rational(10,11)**abs(i-j)
        matrix_controls+=1
# Exact translated block count and weighted surface sums on small tori.
shape_controls=0
for n in range(3,9):
    pts=list(product(range(n),repeat=2))
    def add(a,b):return tuple((x+y)%n for x,y in zip(a,b))
    def dist(a,b):return max(min(abs(x-y),n-abs(x-y)) for x,y in zip(a,b))
    for R in range(0,n//2+1):
        A0={a for a in pts if dist(a,(0,0))<=R}
        boundary={a for a in A0 if any(dist(a,b)==1 and b not in A0 for b in pts)}
        blocks=[{add(x,a) for a in A0} for x in pts]
        for i,k in product(pts,repeat=2):
            count=sum(i in B and k not in B for B in blocks)
            assert count<=dist(i,k)*len(boundary)
        shape_controls+=1
# Exact scalar true-inside restoration and contraction budget tests.
for _ in range(1000):
    q=F(rng.randrange(0,101),100); r=F(rng.randrange(0,101),100)
    b=F(rng.randrange(0,20),5); diam=F(rng.randrange(0,20),5)
    assert min(q,r)*b+(1-min(q,r))*diam<=b+diam*((1-q)+(1-r))
    v=rng.randrange(1,100); N=rng.randrange(v,2*v+1)
    cost=F(rng.randrange(0,v+1),2); D=F(rng.randrange(0,100),3)
    assert (1-F(v,N)+cost/N)*D<=(1-F(v,2*N))*D
print(f'PASS {matrix_controls} exact entrywise inverse proxy checks, {shape_controls} translated block shape/control families, 1000 restoration and contraction reserve checks')
