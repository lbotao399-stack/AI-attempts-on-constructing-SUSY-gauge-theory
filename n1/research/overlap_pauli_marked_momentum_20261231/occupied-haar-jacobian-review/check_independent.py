import sympy as S
from fractions import Fraction as Q
from itertools import product
from random import Random
from math import pi, asin, sin, cos
rng=Random(165519)
# Exact physical Pauli sign check in owner's order.
a,b,c,d=S.symbols("a b c d",real=True); I=S.I
sigma=[S.Matrix([[0,1],[1,0]]),S.Matrix([[0,-I],[I,0]]),S.diag(1,-1)]
M=S.Matrix([[a+I*d,c+I*b],[-c+I*b,a-I*d]])
assert S.simplify(M-a*S.eye(2)-I*(b*sigma[0]+c*sigma[1]+d*sigma[2]))==S.zeros(2)
assert S.factor(M.det())==a*a+b*b+c*c+d*d
assert S.simplify(M*M.conjugate().T-(a*a+b*b+c*c+d*d)*S.eye(2))==S.zeros(2)
# q-left is real linear orthogonal on unit quaternion, exact integer coefficients.
w,x,y,z=S.symbols("w x y z",real=True)
N=S.Matrix([[w+I*z,y+I*x],[-y+I*x,w-I*z]])
P=S.expand(M*N)
coords=S.Matrix([S.re(P[0,0]),S.im(P[0,1]),S.re(P[0,1]),S.im(P[0,0])])
L=coords.jacobian([w,x,y,z])
assert S.simplify(L.T*L-(a*a+b*b+c*c+d*d)*S.eye(4))==S.zeros(4)
# explicit hemisphere cone Jacobian: r³/s using s² + |b|²=1
t,s=S.symbols('t s',positive=True)
J=S.Matrix([[s,-t*b/s,-t*c/s,-t*d/s],[b,t,0,0],[c,0,t,0],[d,0,0,t]])
assert S.factor(J.det()-t**3*(s*s+b*b+c*c+d*d)/s)==0
assert S.factor((J.det()*s-t**3).subs(d*d,1-s*s-b*b-c*c))==0
# radial derivative rank-one expression: det λ²(λ + k r²)
l,k=S.symbols('l k',real=True)
v=S.Matrix([b,c,d]); D=l*S.eye(3)+k*v*v.T
assert S.factor(D.det()-l*l*(l+k*(b*b+c*c+d*d)))==0
r=S.symbols('r',positive=True)
det=S.simplify((l*l*(l+k*r*r)).subs({l:S.sin(r)/r,k:(r*S.cos(r)-S.sin(r))/r**3}))
assert S.simplify(det-S.cos(r)*(S.sin(r)/r)**2)==0
density=S.sin(r)**2/r**2/(2*S.pi**2)
assert S.simplify(det/(2*S.pi**2*S.cos(r))-density)==0
assert S.limit(density,r,0)==1/(2*S.pi**2)
# positive hemisphere global mass exactly half, normalized cap mass exact expression.
mass=S.integrate(4*S.pi*r*r*density,(r,0,S.pi/2))
assert S.simplify(mass-S.Rational(1,2))==0
cap=S.symbols('R',positive=True)
mc=S.simplify(S.integrate(4*S.pi*r*r*density,(r,0,cap)))
assert S.simplify(mc-(cap-S.sin(2*cap)/2)/S.pi)==0
# mutations: wrong sphere factor, missing cos-cancel, ordinary sin/r vs sinc².
assert S.integrate(4*S.pi*r*r*(density*2),(r,0,S.pi/2))==1
assert S.simplify(det/(2*S.pi**2)-density)!=0
assert S.simplify((S.sin(r)/r)/(2*S.pi**2)-density)!=0
# rational cap chord²=2(1-a); boundary and pole (a=1 or -1) exact handling.
delta=Q(21,1000); a_boundary=1-delta*delta/2
assert 2*(1-a_boundary)==delta*delta
assert a_boundary>0 and 2*(1-(-1))>delta*delta
R=2*asin(float(delta)/2)
assert abs(2*(1-cos(R))-float(delta*delta))<1e-14
capmass=(R-sin(2*R)/2)/pi
assert 0<capmass<0.5
print("PASS exact Pauli/quaternion signs, 4x4 orthogonal left map, cone determinant, rank-one radial determinant, cosine cancellation, origin limit, hemisphere mass=1/2, cap mass formula")
print("PASS wrong normalizer ×2, missing cosine cancellation, sinc vs sinc² mutants rejected")
print("cap radius/mass numeric diagnostic",R,capmass)
