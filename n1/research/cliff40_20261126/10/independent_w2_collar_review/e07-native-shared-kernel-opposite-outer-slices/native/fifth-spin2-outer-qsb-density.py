"""Original independent tilt24/40 exact quotient marginal, no marked-data inference."""
from fractions import Fraction as F
from functools import lru_cache
from mpmath import iv
import json
iv.dps=55
def v(a):
 a=F(a);return iv.mpf(a.numerator)/a.denominator
@lru_cache(None)
def Z2(a):
 t=v(a/4)
 u=v(1);sm=u
 for n in range(1,129):
  u*=t/(n*(n+1));sm+=u
 nxt=u*t/(129*130);e=nxt/(1-t/(130*131))
 return sm+iv.mpf([0,1])*e
den=Z2(F(576))*Z2(F(1600))
def prob(a,b,N):
 a,b=F(a),F(b);step=(b-a)/N
 slo=v(0);shi=v(0)
 for k in range(N):
  l=a+k*step;h=l+step
  assert 0<=l<h<=1
  slo+=(Z2(2176+1920*l)*iv.sqrt(v(1-h*h))).a
  shi+=(Z2(2176+1920*h)*iv.sqrt(v(1-l*l))).b
 t=(v(2*step)/iv.pi)/den
 low=(slo*t).a; high=(shi*t).b
 def ex(x):
  sg,man,e,_=x._mpi_[0];return str((-1 if sg else 1)*F(man)*F(2)**e)
 return [ex(low),ex(high)],[float(low),float(high)]
bands=[('3/4','17/20',128),('4/5','1',256),('9/10','1',128)]
mass={a+':'+b:dict(zip(('exact','display'),prob(a,b,n))) for a,b,n in bands}
print(json.dumps(dict(status='TRUE_NORMALIZED_OUTER_QS_B_SCALAR_MARGINAL_ONLY',density='(2/pi)*sqrt(1-b0^2)*Z(sqrt(2176+1920*b0))/(Z(24)*Z(40))',
 q_disk_odd_basis=56,max_positive_q_disk_atoms_with_constant=57,band_mass=mass,conditional_native_q_integration_not_run=True)))
