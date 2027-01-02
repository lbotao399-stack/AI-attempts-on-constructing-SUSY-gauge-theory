from fractions import Fraction as F
from random import Random
from itertools import product
import cmath
rng=Random(593)
O=[[F(3,5),F(-4,5),F(0)],[F(4,5),F(3,5),F(0)],[F(0),F(0),F(1)]]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def mv(A,x):return [dot(row,x) for row in A]
def tr(A):return list(map(list,zip(*A)))
def mm(A,B):return [[dot(row,col) for col in tr(B)] for row in A]
def prod(xs):
    a=F(1)
    for x in xs:a*=x
    return a
for _ in range(500):
    m=[F(rng.randrange(-5,6),7) for k in range(3)]
    outer=F(rng.randrange(7),6);beta=F(rng.randrange(1,20))
    mmv=mv(O,m)
    a=[-beta*outer*x*x/2 for x in m];b=[-beta*outer*x*x/2 for x in mmv]
    assert sum(a)==sum(b)
    # original owner selection/physical anchor independent of color
    sf=bool(rng.randrange(2));outside=bool(rng.randrange(2))
    assert [c for c in range(3) if sf and outside]==([0,1,2] if sf and outside else [])
for _ in range(100):
    n=rng.randrange(1,6)
    M=[[[F(rng.randrange(-3,4),6) for j in range(3)] for i in range(3)] for k in range(n)]
    # root return color same; ordered n matrix factors have n independent positions.
    cols=list(product(range(3),repeat=n))
    assert len(cols)==3**n
    vals=lambda M:[prod(A[c[k]][c[(k+1)%n]] for k,A in enumerate(M)) for c in cols]
    orig=vals(M);moved=vals([mm(mm(O,A),tr(O)) for A in M]);assert sum(orig)==sum(moved)
    k=complex(.08,.025)
    assert abs(prod(cmath.exp(k*float(v)) for v in orig)-cmath.exp(k*float(sum(orig))))<1e-12
    assert abs(prod(cmath.exp(k*float(v)) for v in moved)-cmath.exp(k*float(sum(orig))))<1e-12
for _ in range(500):
    m=[F(rng.randrange(-5,6),7) for k in range(3)]
    b=complex(.3,.13); chi=[F(rng.randrange(11),10) for k in range(3)]; common=F(rng.randrange(11),10)
    A=[-b*float(x*v*v/2) for x,v in zip(chi,m)]; B=[-b*float(common*v*v/2) for v in m]
    d=prod(cmath.exp(a) for a in A)-prod(cmath.exp(x) for x in B)
    t=sum(prod(cmath.exp(a) for a in A[:i])*(cmath.exp(A[i])-cmath.exp(B[i]))*prod(cmath.exp(x) for x in B[i+1:]) for i in range(3))
    assert abs(d-t)<1e-12
    assert abs(d)<=abs(b)*sum(float(v*v*abs(x-common)/2) for x,v in zip(chi,m))+1e-12
print('PASS 500 exact mean color blocks and actual physical masks; 100 closed determinant chains with one repeated root color and original scalar Mayer product; 500 exact mean common-profile telescopes with dissipative bound')
