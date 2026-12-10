#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product

def norm2(v): return sum(x*x for x in v)
def vec(a,b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def unit(a):
    a=list(map(Q,a));d=1+norm2(a)
    return ((1-norm2(a))/d,*(2*x/d for x in a))
def mul(a,b):
    v=vec(a[1:],b[1:])
    return (a[0]*b[0]-dot(a[1:],b[1:]),*(a[0]*b[i]+b[0]*a[i]+v[i-1] for i in range(1,4)))
def inv(a): return (a[0],*(-x for x in a[1:]))
s=Q(49,50)
qs=[unit((Q(i,3),Q(j,4),Q(k,5))) for i,j,k in product(range(-1,2),repeat=3)]
ns=0
for A,B in product(qs,repeat=2):
    assert norm2(A)==norm2(B)==1
    for C in (mul(A,B),mul(B,A),mul(inv(A),B),mul(B,inv(A))):
        # exact rational weak-plaquette+Young bound, incl inverse orientation.
        assert abs(C[0]-B[0])<=1-A[0]+s*(1-B[0])+(1-A[0]**2)/(2*s)
        ns+=1
# algebraic margins, only Taylor polynomials (no floating approximation).
m=0
for i in range(1001):
    theta=Q(2*i,5000)
    assert Q(99,49)*theta**2<=Q(198,245)*theta
    assert theta-theta**3/24>=Q(149,150)*theta
    assert Q(49,50)*(theta-theta**3/24)-Q(99,49)*theta**2>=Q(3,20)*theta
    m+=1
assert Q(49,50)*(Q(2,5)-Q(2,5)**3/24)>Q(19,50)
assert 8*Q(19,50)==Q(76,25)>3
# Convex exterior tangent ball barrier: rational inward points of norm r.
b=0
for r,i,j,k in product([Q(1,8),Q(1,19),Q(2,7)],range(-2,3),range(-2,3),range(-2,3)):
    # rational unit 4-vector in inward hemisphere
    U=unit((Q(i,4),Q(j,4),Q(k,4)))
    d=(-abs(U[0])*r,*(x*r for x in U[1:]))
    assert norm2(d)==r*r
    exterior=(r,0,0,0)
    assert norm2(tuple(x-y for x,y in zip(d,exterior)))>=2*r*r
    b+=1
print(f"PASS {ns} exact quaternion Young-force shifts; {m} rational near angle margins; {b} exterior tangent barrier distance checks; far calendar exponent 76/25 > 3")
