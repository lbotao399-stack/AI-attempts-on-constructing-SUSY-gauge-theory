from fractions import Fraction as F
from itertools import product
import random
random.seed(261231)
def qm(a,b):
 a0,*x=a;b0,*y=b
 dot=sum(v*w for v,w in zip(x,y))
 c=[x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0]]
 return (a0*b0-dot,*(a0*y[i]+b0*x[i]+c[i] for i in range(3)))
def qi(a):return (a[0],*[-x for x in a[1:]])
def qp(l):
 u=(F(1),F(0),F(0),F(0))
 for a in l:u=qm(u,a)
 return u
pool=[(F(3,5),F(4,5),F(0),F(0)),(F(5,13),F(0),F(12,13),F(0)),
      (F(0),F(0),F(0),F(1)),(F(8,17),F(0),F(0),F(15,17))]
checks=0
for n in range(1,9):
 # arbitrary real two-link hard fibers, noncommuting exact SU2.
 A=[random.choice(pool) for _ in range(n)]
 B=[random.choice(pool) for _ in range(n)]
 V=[qm(a,b) for a,b in zip(A,B)]
 for k in range(10):
  for trial in range(7):
   p=[(random.randrange(n),bool(random.randrange(2))) for _ in range(k)]
   mid=[V[i] if b else qi(V[i]) for i,b in p]
   fine=[u for i,b in p for u in ([A[i],B[i]] if b else [qi(B[i]),qi(A[i])])]
   assert qp(mid)==qp(fine) and len(fine)==2*len(p)
   checks+=1
# Original centered parent and actual displaced source/owner site index.
mismatch=False
for m in [2,4,6,8]:
 for L in [3,5,7]:
  n=L*m; sn=n//2+1;sm=m//2+1
  shift=lambda x,s,N:(x+s)%N
  parent=lambda x:((x+(L-1)//2)//L)%m
  for p in range(m):
   orig=[x for x in range(n) if parent(x)==p]
   transported=[shift(x,sn,n) for x in orig]
   assert len(transported)==len(set(transported))==L
   owner_p=shift(p,sm,m)
   assert all(shift(parent(shift(x,-sn,n)),sm,m)==owner_p for x in transported)
   if any(parent(x)!=owner_p for x in transported):mismatch=True
   checks+=1
assert mismatch # naive shifted parent equality false for actual cut offsets.
checks+=1
print('PASS',checks,'exact oriented hard-two row paths and transported ordinary children; naive seam-shift mismatch detected')
