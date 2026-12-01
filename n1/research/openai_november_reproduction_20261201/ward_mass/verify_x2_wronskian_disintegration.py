from fractions import Fraction as Q
from itertools import product
for t in (12,13,16,40,120):
  N=3*t
  y=2**t
  s=Q(y-1,y+1)
  f=Q(3,4)
  u=1-Q(1,y*y)
  g=f*s
  c1=-s*u
  d=f*u
  w=g+c1*d
  assert w==f*s*(1-u*u)>0
  bplus=-f*(s+u)/(1+s*u)
  bminus=-f*(s-u)/(1-s*u)
  assert bplus<0<bminus
  assert bplus+bminus==-2*w/(1-c1*c1)
  k=(-bplus+bminus)/(-bplus-bminus)
  assert k==u*(1-s*s)/(s*(1-u*u))
  assert y<k<3*y
  assert Q(1,y*y)<w<Q(2,y*y)
# Mixed atom measures include explicit equal gap mass with no ad hoc derivative.
for t,uf,us,p0 in product((12,13),(Q(1,3),Q(5,8)),(Q(-1,2),Q(2,5)),(Q(1,7),Q(2,7))):
  p=[p0,(1-p0)/3,(1-p0)*2/3]
  f=[0,Q(3,4),Q(4,3)]
  s=[0,Q(2**t-1,2**t+1),Q(3**t-1,3**t+1)]
  u=[0,uf,us]
  dot=lambda x:sum(pi*xi for pi,xi in zip(p,x))
  fs=dot([a*b for a,b in zip(f,s)])
  fu=dot([a*b for a,b in zip(f,u)])
  su=dot([a*b for a,b in zip(s,u)])
  covariance=sum(p[i]*p[j]*(f[j]-f[i])*(s[j]-s[i]) for i in range(3) for j in range(i+1,3))
  wedge=fs-fu*su
  assert wedge==covariance+dot(f)*dot(s)-fu*su
  assert covariance>=p[0]*p[1]*f[1]*s[1]>0
print('5 exact thermal opposite-arc obstruction scales, 16 folded equal-gap/spin disintegrations')
