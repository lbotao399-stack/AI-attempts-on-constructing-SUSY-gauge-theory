from fractions import Fraction as F
from math import isqrt
P=(F('1.17606e-7'),F('1.59361e-7')); Q=(F('2.81989e-6'),F('2.94960e-6'))
V=(F('9.26443e-7'),F('1.00077e-6')); N0=F('1.96568e-5')
Z=((1+F(39,10000))/(1-F(39,10000)))**2
odd=F(132,1000)
scale=10**14
def sqrt_bounds(x):
 y=x*scale**2
 p=isqrt(y.numerator//y.denominator)
 return F(p,scale),F(p+1,scale)
def calc(bu,bw):
 # physical S/operator error bu and pointwise log(W Pf) change bw.
 T=1/(1-2*bw) # upper bound exp(2*bw)
 def transfer(intv,t):
  return max(F(0),sqrt_bounds(intv[0])[0]-t)**2/T,(sqrt_bounds(intv[1])[1]+t)**2*T
 p=transfer(P,F(1415,1000)*bu);q=transfer(Q,bu);v=transfer(V,bu)
 n=N0+bu+(T-1)*sqrt_bounds(Q[1])[1]+(Z-1)*sqrt_bounds(q[1])[1]
 lo=((1-odd*odd)*p[0]+v[0])/Z-Z*q[1]
 hi=Z*(p[1]+v[1])-q[0]/Z+n*n
 return lo,hi,n
for d in ('0','0.00002','0.00004','0.00006','0.00008','0.0001'):
 d=F(d);l,h,n=calc(F(425,100)*d,66*d)
 print('intercell geodesic budget',float(d),'whole enlarged-fiber G4 enclosure',float(l),float(h))
for s in ('0.00002','0.00004','0.00006'):
 d=F(s);l,h,n=calc(F(56,10)*d,400*d)
 print('all physical geodesic budget',float(d),'whole enlarged-fiber G4 enclosure',float(l),float(h))
for a,b,budget in [(F(425,100),F(66),F('0.000049')),(F(56,10),F(400),F('0.000035'))]:
 lo,hi,n=calc(a*budget,b*budget)
 assert hi<0
 print("CERTIFIED collar",float(budget),"range",float(lo),float(hi),"EN upper",float(n))
 l=F(0); r=F('0.0001')
 for _ in range(60):
  m=(l+r)/2
  if calc(a*m,b*m)[1]<0:l=m
  else:r=m
 print("threshold of this sufficient bound",float(l),float(r))
