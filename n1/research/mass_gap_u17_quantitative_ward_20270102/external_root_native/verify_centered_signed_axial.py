from fractions import Fraction as Q
import random
rng=random.Random(20270102)
one=(Q(1),Q(0),Q(0),Q(0))
def mul(q,r):
 a,b,c,d=q;e,f,g,h=r
 return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def inv(q):return q[0],-q[1],-q[2],-q[3]
def chord2(q):return 2-2*q[0]
def unit():
 v=[Q(rng.randint(-3,3),5) for _ in range(3)];n=sum(x*x for x in v)
 return ((1-n)/(1+n),*(2*x/(1+n) for x in v))
for trial in range(300):
 n=11; links={}
 def shift(x,j,s):return tuple((v+s*(i==j))%n for i,v in enumerate(x))
 def edge(x,j):
  if (x,j) not in links:links[(x,j)]=unit()
  return links[(x,j)]
 def route(root,path):
  q=one;x=root
  for j,s in path:
   q=mul(q,edge(x,j) if s==1 else inv(edge(shift(x,j,-1),j)))
   x=shift(x,j,s)
  return q,x
 def axial(root,x):
  ds=[(v-r)%n for r,v in zip(root,x)]
  ds=[d if 2*d<=n else d-n for d in ds]
  return [(j,1 if d>=0 else -1) for j,d in enumerate(ds) for _ in range(abs(d))]
 root=tuple(rng.randrange(n) for _ in range(4))
 x=tuple((v+rng.randint(-3,3))%n for v in root)
 j=rng.randrange(4);y=shift(x,j,1)
 path=axial(root,x);prefix=[t for t in path if t[0]<=j];tail=[t for t in path if t[0]>j]
 gx,_=route(root,path);gy,_=route(root,axial(root,y))
 alt,ye=route(root,prefix+[(j,1)]+tail)
 assert ye==y and alt==gy
 _,z=route(root,prefix)
 tmax=Q(0)
 for i,s in tail:
  low=z if s==1 else shift(z,i,-1)
  sq,_=route(low,[(j,1),(i,1),(j,-1),(i,-1)])
  tmax=max(tmax,chord2(sq))
  z=shift(z,i,s)
 out=mul(mul(gx,edge(x,j)),inv(gy))
 assert chord2(out)<=4*tmax*len(tail)**2
print("PASS 300 exact rational periodic signed centered axial adjacent route/cancellation and chord bounds.")
