"""Exact local BCH illustration of the triangular gauge completion.
A finite rooted SU(2) triangle; not a transfer or analytic chart estimate.
"""
import sympy as s
from itertools import product
V=s.Matrix
l=s.symbols("l")
def cross(a,b):return a.cross(b)
def dot(a,b):return (a.T*b)[0]
def BCH3(A,B,C):
    # log(exp(l A) exp(l B) exp(-l C))/l through l²
    D=A+B
    E=cross(A,B)/2
    F=(cross(A,cross(A,B))+cross(B,cross(B,A)))/12
    return D-C+l*(E-cross(D,C)/2)+l*l*(F-cross(E,C)/2+(cross(D,cross(D,-C))+cross(-C,cross(-C,D)))/12)
def Y(A,X):return X+l*cross(A,X)+l*l*cross(A,cross(A,X))/2
def coeff(p,k):return s.expand(p).coeff(l,k)
def intrinsic(a,y):return dot(a,a)*dot(a,y)
A=V([1,2,0]);B=V([0,-1,2]);C=V([2,-1,1]);X=V([1,0,-2])
a=BCH3(A,B,C);y=Y(A,X)
# gauge-invariant root family on dressed coordinates; first grade correction is intrinsic color invariant.
raw=dot(a,y)+l*intrinsic(a,y)+l*l*dot(a,a)**2*dot(a,y)
f0=dot(A+B-C,X)
assert coeff(raw,0)==f0
# subtract actual nonlinear completion of grade zero before extracting the next coefficient.
rem=raw-dot(a,y)
assert coeff(rem,1)==intrinsic(A+B-C,X)
rem2=rem-l*intrinsic(a,y)
assert coeff(rem2,2)==dot(A+B-C,A+B-C)**2*dot(A+B-C,X)
checks=0;changed=False
for u0,u1,u2 in product(range(-1,2),repeat=3):
    w1=V([u0,u1,u2]);w2=V([u2,0,u0])
    A1=A-w1;B1=B+w1-w2;C1=C-w2
    aa=BCH3(A1,B1,C1);yy=Y(A1,X)
    r=dot(aa,yy)+l*intrinsic(aa,yy)+l*l*dot(aa,aa)**2*dot(aa,yy)
    assert coeff(r,0)==f0
    if coeff(r,1)!=coeff(raw,1): changed=True
    assert coeff(r-dot(aa,yy),1)==coeff(rem,1)
    assert coeff(r-dot(aa,yy)-l*intrinsic(aa,yy),2)==coeff(rem2,2)
    checks+=3
assert changed
print("PASS",checks,"triangular mode completion under ambient linear gradients; naive first Taylor coefficient is NOT invariant.")
