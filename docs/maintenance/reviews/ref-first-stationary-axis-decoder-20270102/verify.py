from itertools import product
from fractions import Fraction as Q
import random
ncase=0
for n in (2,3,4,5,6):
 # Exhaust both common centered lower endpoints, not hardwired.
 for lower in {-n//2,-((n-1)//2)}:
  if not lower<=0<=lower+n-1:continue
  rng=random.Random(n*31+lower)
  dim=4
  def step(x,s):
   j,d=s;return tuple((u+d*(i==j))%n for i,u in enumerate(x))
  a={(x,j):Q(rng.randint(-8,8),7) for x in product(range(n),repeat=dim) for j in range(dim)}
  def end(x,p):
   for s in p:x=step(x,s)
   return x
  def path(x,p):
   out=Q(0)
   for s in p:
    y=step(x,s);j,d=s;out+=a[(x if d>0 else y,j)]*d;x=y
   return out
  def run(j,d):return [(j,1 if d>=0 else -1)]*abs(d)
  def route(d):return sum((run(j,x) for j,x in enumerate(d)),[])
  def curl(x,j,k):return path(x,[(j,1),(k,1),(j,-1),(k,-1)])
  for root in [tuple(rng.randrange(n) for _ in range(dim)) for _ in range(3)]:
   for d in product(range(lower,lower+n),repeat=dim):
    x=end(root,route(d));phi=path(root,route(d))
    for j in range(dim):
     dd=list(d);dd[j]=lower+(dd[j]+1-lower)%n
     residue=a[x,j]-(path(root,route(dd))-phi)
     before=sum((run(i,d[i]) for i in range(j)),[])
     pre=before+run(j,d[j]);tail=sum((run(i,d[i]) for i in range(j+1,dim)),[])
     value=Q(0)
     for k,sgn in tail:
      prefix=pre+([(k,-1)] if sgn<0 else [])
      value-=sgn*curl(end(root,prefix),j,k)
      # literal based loop evaluates same curvature by Abelian insert
      loop=prefix+[(j,1),(k,1),(j,-1),(k,-1)]+[(a,-b) for a,b in prefix[::-1]]
      assert path(root,loop)==curl(end(root,prefix),j,k)
      pre=pre+[(k,sgn)]
     if d[j]==lower+n-1:value+=path(end(root,before),[(j,1)]*n)
     assert value==residue,(n,lower,d,j,value,residue)
     ncase+=1
print("PASS",ncase,"exact signed centered axial/winding identities")
