from fractions import Fraction as F
from itertools import product
keys=((0,0),(0,1),(1,0),(1,1),(2,0),(2,1))
def jp(v):return dict(zip(keys,map(F,v)))
def mul(x,y):
 return {(s,k):sum(x[a,b]*y[s-a,k-b] for a,b in keys if a<=s and b<=k) for s,k in keys}
def plus(x,y):return {k:x[k]+y[k] for k in keys}
def dif(x,y):return {k:x[k]-y[k] for k in keys}
def quot(x,y):
 out={}
 for s,k in keys:
  out[s,k]=(x[s,k]-sum(y[a,b]*out[s-a,k-b] for a,b in keys[1:] if a<=s and b<=k))/y[0,0]
 return out
def radii(e,den,d):
 if d<=0:raise ValueError('strictly positive native Z lower bound required')
 out={}
 for s,k in keys:
  out[s,k]=(e[s,k]+sum(den[a,b]*out[s-a,k-b] for a,b in keys[1:] if a<=s and b<=k))/d
 return out
r=jp((1,2,3,5,7,11))
regions=(jp((2,-3,1,-5,4,8)),jp((3,1,-4,5,-9,12)))
e=(jp((0,F(1,2000),0,F(-1,3000),0,F(1,4000))),jp((0,F(-1,5000),0,F(1,7000),0,F(-1,11000))))
den=plus(*regions); amp={k:sum(abs(x[k]) for x in regions) for k in keys}
eta={k:sum(abs(x[k]) for x in e) for k in keys}
c=radii(eta,amp,den[0,0])
checks=0
for p,q in product((-1,1),repeat=2):
 old=(jp([p*e[0][k] for k in keys]),jp([q*e[1][k] for k in keys]))
 n=plus(*[plus(mul(r,d),x) for d,x in zip(regions,old)])
 residual=quot(plus(*old),den)
 assert quot(n,den)==plus(r,residual)
 for k in keys:
  assert abs(residual[k])<=c[k]
  checks+=1
assert F(2,3)<1<F(3,2) and c[0,0]==0
print(f'4 exact six-slot identities and {checks} directed centered coefficient bounds; shared zero-order quotient exact')
