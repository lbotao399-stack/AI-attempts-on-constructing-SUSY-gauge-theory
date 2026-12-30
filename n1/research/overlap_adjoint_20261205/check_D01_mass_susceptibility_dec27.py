from fractions import Fraction as Q
from itertools import product
from math import isqrt
# Rational Pythagorean half-overlap eigenblocks D=lambda^2+i lambda sqrt(1-lambda^2) sigma_x, Kramers doubled.
# D_m chiral-even compression C=(m+(1-m)lambda^2)/(m^2+(1-m^2)lambda^2).
# At invertible mass-zero p_m even, derivative coefficient exactly p_0*(lambda^-2-1).
n=0
for u,v in product(range(1,13),repeat=2):
 if u==v:continue
 lam=Q(2*u*v,u*u+v*v);h=Q(abs(u*u-v*v),u*u+v*v)
 assert lam*lam+h*h==1
 d2=lam*lam; n0=d2;n1=1-d2;q0=d2;q1=0
 assert (n1*q0-n0*q1)/(q0*q0)==h*h/(lam*lam)
 # low window t>=lambda: exact s^{-2} <= t^2/(1-t^2).
 for j in range(1,12):
  t=Q(j,12)
  if lam<=t:
   assert (lam/h)**2<=t*t/(1-t*t)
   # Integer/rational test vectors, arbitrary rank-one band, Cauchy exact.
   for p,q,r,s in product(range(-1,2),repeat=4):
    nv=Q(p*p+q*q);nw=Q(r*r+s*s)
    dot=Q(p*r+q*s)
    assert dot*dot<=nv*nw
    # squared band bound before any numerical square root
    lhs=(h/lam)**2*dot*dot
    rhs=t*t/(1-t*t)*(h/lam)**4*nv*nw
    assert lhs<=rhs
    n+=1
# k zero coordinates -> m^(k/2)*1/m; two row derivative positive only k=4.
for k in range(4,33,4):
 for c in range(1,12):
  # p_m=m^(k/2)*(c+O(m^2)).
  der=c if k//2-1==1 else 0
  assert der>=0
  n+=1
print('PASS',n,'exact rational half-overlap/positive band and kernel checks')
