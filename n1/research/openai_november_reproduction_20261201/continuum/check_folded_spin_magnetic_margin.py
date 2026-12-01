"""Folded Ward exact spin-projection and excess fixtures."""
from fractions import Fraction as F
from random import Random
rng=Random(42)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
s=(1,1,1,-1,-1,-1)
n=0
for _ in range(1024):
  u=[F(rng.randrange(1,15),7) for i in s]
  b=[F(rng.randrange(-8,9),9) for i in s]
  k=[F(rng.randrange(7,28),7) for i in s]
  G=dot(u,u)
  g=[dot(u[h:h+3],u[h:h+3]) for h in (0,3)]
  H=[sum(u[i]**2*k[i] for i in range(h,h+3)) for h in (0,3)]
  m=[dot(u[h:h+3],b[h:h+3]) for h in (0,3)]
  j=g[0]-g[1]; d=H[0]-H[1]; Delta=d-j
  B=G*sum(H)-d*j
  C=G*(m[0]-m[1])-j*sum(m)
  w=[G*si*ki*ui-d*ui for si,ki,ui in zip(s,k,u)]
  wp=[w[i]-(s[i]*G*H[i//3]/g[i//3]-d)*u[i] for i in range(6)]
  bp=[b[i]-m[i//3]/g[i//3]*u[i] for i in range(6)]
  nu=sum(u[i]**2*k[i]**2 for i in range(6))
  a=g[0] if Delta>=0 else g[1]
  v=nu-H[0]**2/g[0]-H[1]**2/g[1]
  vu=nu-G-2*abs(Delta)-Delta**2/a
  assert B==2*(g[1]*H[0]+g[0]*H[1])
  assert C==2*g[0]*g[1]*(m[0]/g[0]-m[1]/g[1])
  assert dot(w,b)==B*C/(4*g[0]*g[1])+dot(wp,bp)
  assert dot(wp,wp)==G*G*v and 0<=v<=vu
  assert dot(bp,bp)==dot(b,b)-m[0]**2/g[0]-m[1]**2/g[1]
  assert B/(4*g[0]*g[1])>=1+abs(Delta)/(2*a)
  assert dot(wp,bp)**2<=G*G*v*dot(bp,bp)
  n+=7
print(f"{n} exact folded spin projection and excess checks passed")
