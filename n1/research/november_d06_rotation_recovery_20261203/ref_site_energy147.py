"""Three rectangular singular scales, genuine Gram derivatives, exact circle sign; not Wilson."""
import sympy as m
from itertools import product
S=m.Matrix; I=m.eye; half=m.Rational(1,2)
def E(i,j):
 v=m.zeros(2,3);v[i,j]=1;return v
fields=[E(0,0),E(0,1),E(1,0),E(1,2)]
s0=m.zeros(2);x=m.symbols("x",real=True)
for scale in (1,3,8):
 beta=scale**2
 B=S([[1/m.Integer(scale),0,0],[0,2,0]]);L=B*B.T;D=L.inv()
 root=m.diag(scale,half);u=scale**2
 Hs=[v*B.T+B*v.T for v in fields]
 assert any(h*D!=D*h for h in Hs)
 assert root*L*root==I(2) and D*L*D==D
 C=sum((h*D*h for h in Hs),s0); gram=D*C*D
 assert gram==sum(((root*h*D).T*(root*h*D) for h in Hs),s0)
 # In both orientations sum_i (X_iB)^*(X_iB) <= 2I, etc.;
 # each square contributes 2u^2, then 2 from binomial Cauchy.
 assert (8*u**2*I(2)-gram).is_positive_semidefinite
 WL=sum(((i%3-1)*beta*h for i,h in enumerate(Hs)),s0)
 # Directly differentiate rational inverse for the distinct link-coordinate curves.
 expected=-2*gram
 H0L=s0.copy();direct=s0.copy()
 for i,v in enumerate(fields):
  b=(i%3-1)*beta; ctr=(B+x*v)*(B+x*v).T; inv=ctr.inv()
  H0L-=ctr.diff(x,2).subs(x,0)+b*ctr.diff(x).subs(x,0)
  direct-=inv.diff(x,2).subs(x,0)+b*inv.diff(x).subs(x,0)
 assert direct==expected-D*H0L*D
 assert (D*WL*D).norm()<=8*beta*scale**3
def avg(f):return m.integrate(m.expand_trig(f),(x,0,2*m.pi))/(2*m.pi)
v=1+m.cos(x)/4; q=1-m.cos(x)/2
assert avg(-v.diff(x,2)*q*v)==-m.Rational(1,32)
assert avg(v.diff(x)**2*q)==m.Rational(1,32)
assert avg(-q.diff(x,2)*v**2/2)==-m.Rational(1,16)
print("PASS: 3 rectangular singular scales, 12 derivative curves, covariance-Gram/ordered inverse/drift and exact Haar-circle sign.")
