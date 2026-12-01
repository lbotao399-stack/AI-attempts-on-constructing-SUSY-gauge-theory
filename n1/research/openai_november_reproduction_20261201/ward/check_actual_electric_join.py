#!/usr/bin/env python3
"""Independent exact orientation and joined electric leaf algebra replay."""
import sympy as s
from random import Random
I=s.I
p=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
q=s.symbols('q')
w=s.symbols('w:3')
Q=q*s.eye(2)+I*sum((a*b for a,b in zip(w,p)),s.zeros(2))
for j,pa in enumerate(p):
    assert s.simplify(s.trace((I*pa/2)*Q)/2)==-w[j]/2
    assert s.simplify(s.trace(Q*(I*pa/2))/2)==-w[j]/2
checks=6
cm=lambda A,B:A*B-B*A
ac=lambda A,B:A*B+B*A
rng=Random(528)
for n in (2,3,4):
    for _ in range(15):
        X=s.diag(*[s.Rational(1,k+1) for k in range(n)])
        S=s.Matrix(n,n,[rng.randrange(-3,4) for k in range(n*n)])
        C=S-S.T
        D=s.diag(*[rng.randrange(-3,4) for k in range(n)])
        H=s.diag(*[rng.randrange(-3,4) for k in range(n)])
        Y=cm(C,X)
        J=cm(D,C)
        P=cm(H,C)
        assert cm(D,H)==s.zeros(n)
        assert ac(D,Y)*H-cm(C,ac(D,X)*H)==ac(J,X)*H+ac(D,X)*P
        assert H*ac(D,Y)-cm(C,H*ac(D,X))==P*ac(D,X)+H*ac(J,X)
        assert ac(J,X)*H==ac(J*H,X)+J*cm(X,H)
        assert H*ac(J,X)==ac(H*J,X)+cm(H,X)*J
        assert cm(D,Y)*H-cm(C,cm(D,X)*H)==cm(J*H,X)-J*cm(H,X)+cm(D,X)*P
        # Distinguish a surviving diagonal anticommutator from a commutator.
        U=s.eye(n)
        assert ac(U,X)==2*X and cm(U,X)==s.zeros(n)
        checks+=7
print(f"PASS: {checks} exact temporal leaf orientation and joined contact checks")
