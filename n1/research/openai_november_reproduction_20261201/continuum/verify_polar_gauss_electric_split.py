#!/usr/bin/env python3
"""Exact covariant graph contraction and screened residual checks."""
import sympy as s
from random import Random

I=s.eye(3)
R=[I,s.Matrix([[0,-1,0],[1,0,0],[0,0,1]]),
   s.Matrix([[1,0,0],[0,0,-1],[0,1,0]])]
edges=[(0,1),(1,2),(2,0)]
rng=Random(319774)
tests=0
for ids in [(0,0,0),(0,1,2),(2,1,2),(2,0,0)]:
    d=s.zeros(9,9)
    for k,((a,b),i) in enumerate(zip(edges,ids)):
        d[3*k:3*k+3,3*a:3*a+3]=I
        d[3*k:3*k+3,3*b:3*b+3]=-R[i]
    L=d.T*d
    for m2 in [s.Rational(1,100),s.Rational(1,3),s.Rational(1)]:
        G=(m2*s.eye(9)+L).inv()
        assert d.T*(s.eye(9)-d*G*d.T)==m2*G*d.T
        assert G*d.T*d*G+ m2*G**2==G
        # Exact form for the spectral max 1/(4 mu^2) minus G L G.
        assert s.eye(9)/(4*m2)-G*L*G==(G*(L-m2*s.eye(9)))**2/(4*m2)
        tests+=3
        for _ in range(6):
            D=s.Matrix([rng.randrange(-3,4) for k in range(9)])
            A=s.Matrix([rng.randrange(-3,4) for k in range(9)])
            q=d.T*A
            lam=G*q
            rem=A-d*lam
            assert D.dot(A)==D.dot(rem)+(d.T*D).dot(lam)
            assert d.T*rem==m2*lam
            tests+=2
print(f"PASS: {tests} exact pointwise Gauss contraction checks")
