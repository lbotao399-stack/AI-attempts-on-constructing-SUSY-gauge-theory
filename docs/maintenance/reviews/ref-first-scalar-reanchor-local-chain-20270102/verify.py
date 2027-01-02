from itertools import product
import random
rng=random.Random(414)
def route(d):return [(i,1 if x>=0 else -1)for i,x in enumerate(d)for _ in range(abs(x))]
def pad(p):return [z for i,s in p if s==1 for z in ((i,s),(i,-s))]
def net(p):return [sum(s for j,s in p if i==j)for i in range(4)]
def pos(p):return tuple(net(p))
def lower(x,s,t):
 x=list(x)
 for i,sign in (s,t):
  if sign<0:x[i]-=1
 return tuple(x),s[0],t[0]
def read(f):
 x,i,j=f
 def adv(i):return tuple(z+(k==i)for k,z in enumerate(x))
 return [(x,i),(adv(i),j),(adv(j),i),(x,j)]
n=0
for _ in range(200):
 u=tuple(rng.randrange(-4,5)for i in range(4));v=tuple(rng.randrange(-4,5)for i in range(4))
 d=tuple(y-x for x,y in zip(u,v))
 p=route(u)+route(d);q=route(v)
 assert net(p)==net(q)
 a=p+pad(q);b=q+pad(p);assert sorted(a)==sorted(b)
 k=len(a);swaps=0
 for j,s in enumerate(b):
  i=a.index(s,j)
  while i>j:
   x=pos(a[:i-1]);s,t=a[i-1:i+1]
   f=lower(x,s,t);assert all(sum(abs(z)for z in y)<=k+2 for y,_ in read(f))
   a[i-1],a[i]=a[i],a[i-1];i-=1;swaps+=1;n+=1
   assert len(a)==k
 assert a==b and swaps<=k*k
print("PASS",n,"literal only-swap square read/hull checks")
