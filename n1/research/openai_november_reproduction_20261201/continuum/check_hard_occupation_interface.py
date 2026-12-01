import sympy as s
from random import Random
q=Random(2142)
I=s.eye(4)
P0=s.diag(1,1,0,0)
P2=s.diag(0,0,0,1)
# Rational orthogonal basis mixing the reference charges.
U=s.Matrix([[s.Rational(3,5),0,0,s.Rational(4,5)],[0,1,0,0],
            [0,0,1,0],[-s.Rational(4,5),0,0,s.Rational(3,5)]])
P=U*s.diag(1,1,0,0)*U.T
Q=I-P
L=U*s.diag(1,2,5,7)*U.T
rho=U*s.diag(2,3,1,1)*U.T/7
checks=0
for _ in range(29):
    R=s.Matrix(4,4,[q.randrange(-4,5) for _ in range(16)])
    A=s.Matrix(4,4,[q.randrange(-4,5) for _ in range(16)])
    A=A-P2*A*P0
    H=P0*R*P2+P2*R.T*P0
    F=U*s.diag(0,0,q.randrange(-4,5),q.randrange(-4,5))*U.T
    D=H*F*A
    assert P0*D*P0==P0*H*(P2*F-F*P2)*A*P0
    assert D-P0*D*P0==(I-P0)*D+P0*D*(I-P0)
    C=L*R-R*L
    h=s.trace(rho*P*R*Q*R.T*P)
    c=s.trace(rho*P*C*Q*C.T*P)
    assert 9*h<=c
    checks+=3
print(f"PASS: {checks} exact hard-occupation commutator and thermal separation checks")
