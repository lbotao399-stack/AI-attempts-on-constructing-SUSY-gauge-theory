"""Exact ordered lifted row-pair convolution/reanchor, not a measured physical metric cap."""
from random import Random
from fractions import Fraction as F
from collections import defaultdict
from itertools import product,permutations
R=Random(20270102)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def mod(a,n):return tuple(x%n for x in a)
refs=0;wind=0
for n in (3,4,5,6):
 for _ in range(20):
  sites=list(product(range(n),repeat=4));planes=3
  E={}
  for alpha in range(3):
   for a in range(planes):
    for z in [tuple(R.randrange(-n,n+1) for i in range(4)) for j in range(3)]:E[alpha,a,z]=F(R.randrange(-7,8),13)
  cd=F(1,7);conv=defaultdict(F)
  for a in range(planes):conv[a,a,(0,0,0,0)]+=cd/2
  for (alpha,a,z1),v in E.items():
   for (be,b,z2),w in E.items():
    if alpha==be:conv[a,b,sub(z2,z1)]+=v*w/2
  # Test exact per-first-plaquette coefficient before summing roots.
  selected=R.choice(sites);got=defaultdict(F)
  for a in range(planes):got[a,a,(0,0,0,0)]+=cd/2
  for (alpha,a,z1),v in E.items():
   x=mod(sub(selected,z1),n);assert mod(add(x,z1),n)==selected
   for (be,b,z2),w in E.items():
    if alpha!=be:continue
    d=sub(z2,z1);assert mod(add(selected,d),n)==mod(add(x,z2),n)
    got[a,b,d]+=v*w/2;wind+=any(abs(i)>=n for i in d);refs+=1
  assert dict(got)==dict(conv)
  # True signed oriented-start maps preserve reanchor at physical endpoint using same lift.
  h=R.choice(list(permutations(range(4))));sg=[R.choice((-1,1)) for i in range(4)];t=R.choice(sites)
  def Hv(x):
   y=[0]*4
   for i in range(4):y[h[i]]=sg[i]*x[i]+t[h[i]]
   return mod(y,n)
  for z in [k[2] for k in E]:
   x=mod(sub(selected,z),n);dz=[0]*4
   for i in range(4):dz[h[i]]=sg[i]*z[i]
   assert Hv(selected)==mod(add(Hv(x),dz),n)
  # Real finite rooted quadratic: compare total original row square with reanchored coefficients.
  # use a small sample of all sites to keep exact replay cheap; complete every root in n=3 cases.
  if n==3:
   b={(x,a):F(R.randrange(-5,6),11) for x in sites for a in range(planes)}
   raw=cd/2*sum(v*v for v in b.values());out=0
   for x in sites:
    for alpha in range(3):
     v=sum(p*b[mod(add(x,z),n),a] for (al,a,z),p in E.items() if al==alpha);raw+=v*v/2
    for (a,c,d),v in conv.items():out+=v*b[x,a]*b[mod(add(x,d),n),c]
   assert raw==out
print(f'PASS {refs} exact ordered full-lift comparisons ({wind} winding displacements), 80 per-root coefficient identities and signed anchor moves, complete periodic quadratic replay on n=3')
# Exact direct centered-root parent population and old-own shift, one scalar label per root/key.
parent_cases=0
for M,L in ((3,3),(4,3),(3,5)):
 N=M*L;c=(L-1)//2
 # 1-axis representative check; product applies coordinatewise, old author root restored exactly once.
 for cf,cc in product(range(N),range(M)):
  before={};after=defaultdict(list)
  for u in range(N):
   old=(u+cf+1)%N;par=((u+c)%N)//L;new=(par+cc+1)%M
   assert old not in before
   before[old]=u
   after[new].append(u)
  assert sorted(v for z in after.values() for v in z)==list(range(N))
  for new,us in after.items():
   for u in us: assert (new-cc-1)%M==((u+c)%N)//L
  parent_cases+=1
print(f'PASS {parent_cases} exact centered own-root/parent finite index populations')
