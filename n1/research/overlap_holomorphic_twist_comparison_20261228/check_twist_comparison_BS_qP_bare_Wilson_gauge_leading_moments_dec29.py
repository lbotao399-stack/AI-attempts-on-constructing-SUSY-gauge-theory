from fractions import Fraction as F
from itertools import combinations,permutations
def eps(a,b,c):return 0 if len({a,b,c})<3 else (1 if (b-a)%3==1 else -1)
def path(mu,nu,base=None):
 x=[F(0)]*4 if base is None else [F(y) for y in base];out=[]
 for a,sg in [(mu,1),(nu,1),(mu,-1),(nu,-1)]:
  y=x.copy();y[a]+=F(sg,2);out.append((a,sg,y));x[a]+=sg
 return out
def clover(mu,nu):
 for a,b in [(0,0),(-1,0),(-1,-1),(0,-1)]:
  root=[0]*4;root[mu]=a;root[nu]=b;es=path(mu,nu,root)
  for i,(ax,sg,x) in enumerate(es):
   y=x.copy();y[ax]-=F(sg,2)
   if not any(y):yield es[i:]+es[:i];break
for mu,nu in combinations(range(4),2):
 for a,b in [(a,b) for a in range(4) for b in range(4)]:
  z=0
  for es in clover(mu,nu):
   for j,i in combinations(range(4),2):
    aj,sj,xj=es[j];ai,si,xi=es[i]
    z+=F(sj*si,4)*(int(aj==a and ai==b)-int(aj==b and ai==a))
  assert z==2*(int(a==mu and b==nu)-int(a==nu and b==mu)),(mu,nu,a,b,z)
print('PASS exact clover quadratic low 96')
for a,b,c in [(a,b,c) for a in range(4) for b in range(4) for c in range(4)]:
 z=0;K=[F(0)]*4;L=[F(0)]*4
 for mu,nu in combinations(range(4),2):
  es=path(mu,nu)
  for ijk in combinations(range(4),3):
   ee=[es[j] for j in ijk]
   for perm in permutations(range(3)):
    if any(ee[j][0]!=[a,b,c][perm[j]] for j in range(3)):continue
    ee2=[ee[perm.index(j)] for j in range(3)]
    (aa,sa,x),(bb,sb,y),(cc,sc,t)=ee2
    w=eps(*perm)*sa*sb*sc;z+=w
    for j in range(4):K[j]+=w*(y[j]-x[j]);L[j]+=w*(t[j]-x[j])
 assert z==0
 # add d_B d_B^* variation in actual e color units
 K[b]+=2*int(a==c);K[a]+=2*int(b==c);L[a]+=2*int(b==c)
 for j in range(4):
  assert K[j]==4*int(a==b and j==c)
  assert L[j]==2*int(a==b and j==c)+4*int(b==c and j==a)-4*int(a==c and j==b)
print('PASS exact Wilson plus background gauge-fix cubic low 64')
