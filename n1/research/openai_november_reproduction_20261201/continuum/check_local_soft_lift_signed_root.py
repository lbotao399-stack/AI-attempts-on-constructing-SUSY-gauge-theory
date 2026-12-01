"""Exact nonscalar soft compression and physical low-tilt trace controls."""
import sympy as S
from itertools import combinations, product
Q=S.Rational
B=S.diag(Q(3,4),Q(7,8),Q(5,4))
R=S.diag(Q(1,8),Q(1,4),0)
v=S.Matrix([Q(3,5),Q(4,5),0])
P=v*v.T
V=2*R*P*R
assert B*V!=V*B and V.rank()==1
assert S.trace(V)==2*S.trace(P*R*R)
assert (B+V).det()/B.det()==1+S.trace(B.inv()*V)
T=S.Matrix([[5,1,0],[1,4,1],[0,1,3]])
Z=S.trace(T**8)
for r,t in product((Q(1,8),Q(1,3)),repeat=2):
    X=S.eye(3)+r*P
    p=S.Matrix([0,Q(5,13),Q(12,13)])
    Y=S.eye(3)+t*p*p.T
    assert X*Y!=Y*X
    for j in range(1,8):
        A=S.trace(T**(8-j)*X*T**j*Y)
        assert A>=0 and A*A<=S.trace(T**8*X*X)*S.trace(T**8*Y*Y)
# Explicit exact smooth trace derivatives via two link-space root frames.
x=S.symbols('x')
H=S.Matrix([[1,-x],[-x,1]])
f=lambda z:(Q(1,2)-z)**2
assert S.simplify(S.diff(S.trace((H-Q(1,2)*S.eye(2))**2),x)
    -S.trace(2*(H-Q(1,2)*S.eye(2))*H.diff(x)))==0
print("Nonscalar mass trace cost and 28 noncommuting physical two-slice moment comparisons pass.")
# Two distinct positive marks at unequal gaps need not have positive trace.
T0=S.diag(1,Q(1,2))
f=S.Matrix([1,2]);g=S.Matrix([-1,2])
X0=S.eye(2)+100*f*f.T
Y0=S.eye(2)+100*g*g.T
actual=S.trace(T0**7*X0*T0*Y0)
assert actual<0
assert actual*actual<=S.trace(T0**8*X0*X0)*S.trace(T0**8*Y0*Y0)
print("Distinct positive marks: exact negative unequal-gap trace, modulus bound passes.")
# Pure normalized signed mixed-word difference: an unchanged bounded pin
# and two differing positive but noncommuting relative marks.
L=S.Matrix([[2,1],[1,3]])
D=S.diag(Q(1,100),Q(1,100))
P0=S.Matrix([[0,1],[1,0]])
Z0=S.trace(L**4)
c=Q(1,100)
Pbefore=S.trace(L**2*P0*L**2)
Pafter=S.trace((L+D)*L*P0*L*(L+D))
assert abs(Pafter-Pbefore)<=Z0*((1+c)**2-1)
print("Exact unchanged marked-source difference under two local soft slices passes.")
