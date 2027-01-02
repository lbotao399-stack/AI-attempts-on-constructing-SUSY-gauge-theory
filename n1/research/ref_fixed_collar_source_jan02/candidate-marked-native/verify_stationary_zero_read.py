"""Exact signed local path curl/complete AP test shift geometry."""
from collections import Counter
from itertools import product, combinations
import random
random.seed(258)
def step(x,i,s=1):return tuple(v+s*(j==i) for j,v in enumerate(x))
def signed_path(x):return [(i,1 if v>0 else -1) for i,v in enumerate(x) for _ in range(abs(v))]
def path(start,dirs):
 E=Counter();x=start
 for i,s in dirs:
  if s>0:E[x,i]+=1;x=step(x,i)
  else:x=step(x,i,-1);E[x,i]-=1
 return E,x
def add(a,b,c=1):
 for k,v in b.items():a[k]+=c*v
 for k in list(a):
  if not a[k]:del a[k]
def positive_face(x,i,j):
 assert i<j
 return Counter({(x,i):1,(step(x,i),j):1,(step(x,j),i):-1,(x,j):-1})
def signed_face(x,a,sa,b,sb):
 y=step(x,a,-1) if sa<0 else x;y=step(y,b,-1) if sb<0 else y
 i,j=sorted((a,b));sgn=(1 if a==i else -1)*sa*sb
 return {e:sgn*v for e,v in positive_face(y,i,j).items()}
root=(0,0,0,0);n=0
for x in product(range(-3,4),repeat=4):
 for i in range(4):
  y=step(x,i);A=signed_path(x)+[(i,1)];B=signed_path(y)
  R=Counter();cur=A[:]
  # move appended i step left over all later axes
  j=len(cur)-1
  while j>0 and cur[j-1][0]>i:
   a,sa=cur[j-1];b,sb=cur[j]
   _,z=path(root,cur[:j-1])
   add(R,signed_face(z,a,sa,b,sb));cur[j-1:j+1]=[cur[j],cur[j-1]];j-=1
  if j>0 and cur[j-1]==(i,-1):
   del cur[j-1:j+1]
  assert cur==B
  E,_=path(root,A);D,_=path(root,B);add(E,D,-1)
  # drop zero entries after cancellations already present in path
  E=Counter({k:v for k,v in E.items() if v})
  assert E==R
  n+=1
# Complete AP test support shifts using (−N/2,N/2] representatives.
def rep(x,N):
 r=x%N
 return r if 2*r<=N else r-N
np=0
for N in range(2,13):
 def wap(test,p):
  a=tuple(rep(x,N) for x in p)
  return sum(v*(-1)**sum((b-c)//N for b,c in zip(z,a)) for z,v in test.items() if all((b-c)%N==0 for b,c in zip(z,a)))
 for _ in range(107):
  p=tuple(random.randrange(N) for _ in range(4));o=tuple(random.randrange(-4*N,4*N) for _ in range(4));y=tuple((x+z)%N for x,z in zip(p,o))
  k=tuple((rep(x,N)+z-rep(q,N))//N for x,z,q in zip(p,o,y))
  # explicit signed seam crossing along canonical word
  e=1;cur=p
  for i,s in signed_path(o):
   if (s>0 and cur[i]==N//2%N) or (s<0 and (cur[i]-1)%N==N//2%N):e=-e
   cur=tuple((v+s*(j==i))%N for j,v in enumerate(cur))
  assert cur==y and e==(-1)**sum(k)
  # compact discrete test supported on actual wrapped representatives of p
  t={tuple(rep(v,N)+N*random.randrange(-2,3) for v in p):random.randrange(-5,6) for _ in range(12)}
  shift={tuple(z+d for z,d in zip(x,o)):v for x,v in t.items()}
  assert e*wap(t,p)==wap(shift,y)
  np+=1
print("PASS",n,"exact signed tree path curl fillings;",np,"actual AP complete composite test shift identities")
