#!/usr/bin/env python3
from fractions import Fraction as F
import itertools
import sympy as s

I=s.eye(3)
X=s.Matrix([[1,0,0],[0,0,-1],[0,1,0]])
Y=s.Matrix([[0,0,1],[0,1,0],[-1,0,0]])
Z=s.Matrix([[0,-1,0],[1,0,0],[0,0,1]])
B=[s.eye(2),s.diag(-1,1),s.Matrix([[0,1],[-1,0]]),s.diag(s.I,-s.I)]
checks=0
for (H,n),spin in itertools.product(zip((X,Y,Z),(0,1,2)),B):
    W=s.kronecker_product(H,spin)
    A=(s.eye(6)-W).H*(s.eye(6)-W)
    P=s.kronecker_product(s.diag(*[int(i!=n) for i in range(3)]),s.eye(2))
    Q=s.eye(6)-P
    assert s.simplify(P*A*Q)==s.zeros(6)
    rows=[2*i+j for i in range(3) if i!=n for j in range(2)]
    A0=A.extract(rows,rows)
    m=min(A0.eigenvals())
    assert all(v>=0 for v in (A-m*P).applyfunc(s.simplify).eigenvals())
    checks+=2
for n,m in itertools.combinations(range(3),2):
    A=s.diag(*[2-int(i==n)-int(i==m) for i in range(3)])
    assert min(A.eigenvals())==1
    checks+=1
assert F(7,4)/18-F(3,2)/20==F(1,45)
assert F(1,20)+F(7,4)<2
checks+=2
print(f"PASS: {checks} exact tensor holonomy and exponent checks")
