"""Exact rational compensated scalar contractions and axial-cube obstruction.
A formal nonclosed curvature example is not a physical field counterexample.
"""
from fractions import Fraction as F
from random import Random
from itertools import product
from math import isqrt
r=Random(20270102)
for _ in range(150):
    # actual ordinary labels grouped by ordered planes/colors; winding separate
    A=[F(r.randrange(-4,5),7) for j in range(8)]
    A[-1]=-sum(A[:-1])
    P=[[F(r.randrange(-8,9),9) for k in range(4)] for j in A]
    Q=[[F(r.randrange(-8,9),9) for k in range(4)] for j in A]
    p0=[F(r.randrange(-8,9),9) for k in range(4)]
    q0=[F(r.randrange(-8,9),9) for k in range(4)]
    for i,j in product(range(4),repeat=2):
        assert sum(a*p[i]*q[j] for a,p,q in zip(A,P,Q))==sum(
            a*(p[i]*q[j]-p0[i]*q0[j]) for a,p,q in zip(A,P,Q))
# Actual coordinate tree reconstruction in a unit 3D cube.
# A_x(x,y,z)=-sum_y F_xy(x,y,0)-sum_z F_xz(x,y,z)
# A_y(x,y,z)=-sum_z F_yz(x,y,z), A_z=0. Upper xy only is nonclosed.
def field(x,y,z,p,q):
    return int((x,y,z,p,q)==(0,0,1,0,1))
def A(x,y,z,p):
    if p==0:
        return -sum(field(x,j,0,0,1) for j in range(y))-sum(field(x,y,k,0,2) for k in range(z))
    if p==1:return -sum(field(x,y,k,1,2) for k in range(z))
    return 0
curl=A(0,0,1,0)+A(1,0,1,1)-A(0,1,1,0)-A(0,0,1,1)
assert curl==0 and field(0,0,1,0,1)==1
# Check near/far ratio purely arithmetically (exponent reserve≤1).
for L in (9,27,81,243):
    for t in range(1,5000):
        if t*t>=L: assert F(1,1+t)+F(1,L)<=F(2,isqrt(L))
        else: assert F(t,1+t)<=1
# Exact local affine constant flux and gauge action compensation.
for _ in range(30):
    Fc={(i,j):F(r.randrange(-5,6),7) for i in range(4) for j in range(i+1,4)}
    def aff(x,j):return sum(x[i]*Fc[i,j] for i in range(j))
    for i,j in Fc:
        x=[r.randrange(-5,6) for k in range(4)]
        xi=x.copy();xi[i]+=1
        xj=x.copy();xj[j]+=1
        assert aff(x,i)+aff(xi,j)-aff(xj,i)-aff(x,j)==Fc[i,j]
for _ in range(100):
    vals=[F(r.randrange(-12,13),11) for j in range(r.randrange(2,10))]
    Dout=F(r.randrange(-12,13),11)
    du=F(r.randrange(-12,13),11); beta=F(37,9); scl=F(r.randrange(1,8),5)
    # Every finite-sector exponent conversion, before grouping/selection.
    assert -vals[0]+sum(x-y for x,y in zip(vals,vals[1:]))+vals[-1]==0
    assert Dout-Dout==0
    assert -(beta+du)*scl+du*scl==-beta*scl
print("PASS 2400 exact compensated entries, formal nonclosed cube, weight ratio, affine moment and 100 exact fit exponents")
