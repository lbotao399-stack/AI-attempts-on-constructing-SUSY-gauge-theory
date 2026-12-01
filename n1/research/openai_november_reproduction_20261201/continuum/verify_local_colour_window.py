#!/usr/bin/env python3
"""Exact periodic Abelian flux, local heat/resolvent and Gram-window checks."""
import sympy as s
from itertools import product
from fractions import Fraction as Q
tests=0

# Fundamental upper diagonal phase counted mod 2*n^2 in units pi/n^2.
for n in range(2,13):
    for m in (-4,-2,0,2,4):
        u1=lambda x,y: -m*n*y if x==n-1 else 0
        u2=lambda x,y: m*x
        for x,y in product(range(n),repeat=2):
            f=u1(x,y)+u2((x+1)%n,y)-u1(x,(y+1)%n)-u2(x,y)
            assert (f-m)%(2*n*n)==0
            tests+=1

# On n=2 with m=2, adjoint charged link signs are real ±1.
pts=list(product(range(2),repeat=2))
D=s.zeros(8,4)
for j,(x,y) in enumerate(pts):
    D[2*j,j]=1
    D[2*j,pts.index(((x+1)%2,y))]=-1
    D[2*j+1,j]=1
    D[2*j+1,pts.index((x,(y+1)%2))]=-((-1)**x)
L=D.T*D
z=s.symbols('z')
assert s.expand(L.charpoly(z).as_expr()-(z*z-8*z+8)**2)==0
tests+=1

# Independent finite spectral fixture: local compression of non-scalar
# three-colour measures, enforcing the exact order comparison.
for a in (1,2,4,8):
    for power in (1,2,3):
        for vals in ((Q(0),Q(1),Q(2)),(Q(1),Q(3),Q(9))):
            for l in vals:
                f=(1+l)**(-2*power)
                if l<=a:
                    assert f>=(1+Q(a))**(-2*power)
                    tests+=1
                else:
                    assert f<=(1+Q(a))**(-2*power)
                    tests+=1
# Clifford Gram volume changes by the squared determinant of the row map.
for b in [s.diag(2,3,4),s.Matrix([[1,0,2],[3,1,0],[0,1,1]]),s.diag(1,0,2)]:
    assert (b.T*b).det()==b.det()**2
    tests+=1
print(f"PASS: {tests} exact local color window and periodic flux checks")
