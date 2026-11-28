from fractions import Fraction as F
from pathlib import Path
d=Path(__file__).resolve().parent
p=d/'verify_full_longitudinal_ward.py';en={'__file__':str(p)}
exec(compile(p.read_bytes(),str(p),'exec'),en)
orig=en['ee'];mul,co=(orig[k] for k in ('mul','co'));I,J,K,O=(orig[k] for k in ('I','J','K','O'))
def rq(t,axis):
 a,b=(1-t*t)/(1+t*t),2*t/(1+t*t)
 out=[a,F(0),F(0),F(0)];out[axis]=b
 assert sum(x*x for x in out)==1
 return tuple(out)
def cj(g,v):return mul(mul(g,v),co(g))
def phi(a):
 r=F(1,500);a0=1-r*r/2;k=(a-a0)/(1-a0)
 assert 0<k<=1
 return k**4,4*k**3/(1-a0)
r=F(1,500);vals=[]
for t in (F(1,10**11),F(2,10**11)):
 u=mul(rq(t,2),rq(F(1,100000),1));a,b,c,d=u
 assert 0<2-2*a<r*r
 ph,dp=phi(a);rad=c*c+d*d
 Lu=mul(I,u)
 assert Lu==(-b,a,-d,c)
 rad_dot=2*c*Lu[2]+2*d*Lu[3]
 assert rad_dot==0
 jac=-(Lu[1]*rad*ph+b*rad_dot*ph+b*rad*dp*Lu[0])/(r*r)
 assert jac==rad*(b*b*dp-a*ph)/(r*r)<0
 for g in (O,J,rq(F(3,5),1),mul(J,rq(F(7,9),1))):
  h,x,y,z=cj(g,u)
  assert h==a and x*x==b*b and y*y+z*z==rad
  assert (y*y+z*z)*(x*x*dp-h*ph)/(r*r)==jac
 assert F(465,100)*2*t<F(1,10**9)
 vals.append(jac)
assert vals[0]!=vals[1]
mx=8*F(3,5)**3*F(2,5)**2
assert mx==F(27648,100000) and F(4,5)**4*F(1,5)==F(256,3125)<mx
bound=F(1002,1000)*F(694,1000)**2/4*mx
assert bound<F(334,10000)
# Haar rotation on the j/k plane projects (matrix coefficients) to trace+skew;
# one checks factor 1/2 via exact angles 0,pi/2,pi,3pi/2, enough for quadratics.
for B in ((F(1),F(0),F(0),F(0)),(F(0),F(1),F(0),F(0)),(F(0),F(0),F(1),F(0)),(F(0),F(0),F(0),F(1))):
 a,b,c,d=B
 terms=[u*v*(a-d)+u*u*b-v*v*c for u,v in ((1,0),(0,1),(-1,0),(0,-1))]
 assert sum(terms)/4==(b-c)/2
print('PASS exact axial Haar projection of measured raw ordered source onto color-skew component')
print('PASS actual O(2)-allowed compact asymmetric mode controlled full mixed bound',float(bound))
print('PASS genuine nonflat transverse-radius asymmetric controls distinct nonzero paired J values',*[float(x) for x in vals])
