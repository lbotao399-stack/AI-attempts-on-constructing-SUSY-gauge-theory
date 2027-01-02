import random
from itertools import product
r=random.Random(92)
n=0
for N in (7,12,23):
 for _ in range(150):
  x=[r.randrange(N)for _ in range(4)]
  u=[r.randrange(-10,11)for _ in range(4)];v=[r.randrange(-10,11)for _ in range(4)]
  b=max(map(abs,u+v))
  y=u[:]
  for j in range(4):
   z=v[j]-u[j];s=1 if z>=0 else -1
   for i in range(abs(z)):
    p=y[:]
    if s<0:p[j]-=1
    assert max(map(abs,p))<=b
    y[j]+=s
    assert max(map(abs,y))<=b
    # Original signed storage isometry plus one predecessor.
    for signs in ((1,1,1,1),(-1,1,-1,1)):
     pp=[a*s for a,s in zip(p,signs)]
     if signs[j]<0:pp[j]-=1
     d=max(min(z%N,(-z)%N) for z in pp)
     assert d<=b+1
     n+=1
  assert y==v
print("PASS",n,"exact canonical path box and signed predecessor checks")
