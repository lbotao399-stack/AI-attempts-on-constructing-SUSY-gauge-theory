from fractions import Fraction as Q
from itertools import product,combinations
from math import factorial
from collections import Counter
import json
L=6; xyz=list(product(range(L),repeat=3)); eds=[]; idx={}
def mv(p,d):return tuple((x+(i==d))%L for i,x in enumerate(p))
for x in xyz:
 for d in range(3):
  y=mv(x,d); idx[frozenset((x,y))]=len(eds);eds.append((x,y))
# Translations and axis permutations carry any plaquette to this one.
x=(0,0,0); y=mv(x,0); z=mv(x,1); w=mv(y,1)
corn=(x,y,w,z)
p={idx[frozenset(pair)] for pair in zip(corn,corn[1:]+corn[:1])}
cc=Counter()
# Record number of external vertices in each rooted attached tree.
for i,j in combinations([k for k in range(648) if k not in p],2):
 a,b=eds[i],eds[j]; common=set(a)&set(b)
 if common:
  comp=set(a+b); roots=comp&set(corn)
  assert len(roots)<=1 or set(a)&set(corn) and set(b)&set(corn)
  if len(roots)==2:
   assert not (common&set(corn))
   # Would be two-step outside shortcut connecting two corners, adding a second square.
   raise AssertionError((a,b,corn))
  arr=[len(comp)-1 if u in roots else 0 for u in corn]
  inner=int(bool(roots) and not (common&set(corn))) # one depth-2 rooted branch
  kind='depth2' if inner else ('joint_root' if roots else 'remote_joined')
 else:
  arr=[int(u in a)+int(u in b) for u in corn]
  inner=0
  kind={0:'remote_disjoint',1:'one_root',2:'two_roots'}[sum(arr)]
 assert sum(arr)<=2
 cc[(kind,tuple(arr),inner)]+=1
tot=Counter()
for (cat,u,i),n in cc.items():tot[cat]+=n
assert sum(tot.values())==644*643//2
def It(n,k):return Q(4**(2*k+n),factorial(k)*factorial(k+n))
def Ib(n,k=25):
 lo=sum(It(n,j) for j in range(k+1)); d=Q(16,(k+2)*(k+n+2))
 return (lo,lo+It(n,k+1)/(1-d))
I1=Ib(1)[0]
q=lambda n:Ib(n+1)[1]/I1
small=sum((n+1)**2*q(n) for n in (2,4))
large=sum((n+1)**2*q(n) for n in (2,4,6,8))
def aq(n): return Q(2*4**n,factorial(n+1))
def local(M,arr):
 # Consecutive edge labels meet at corner i, linking edge i-1 to i.
 W=tuple(4+4*n for n in arr)
 # shortest distance from each possible maximizing link. Different shifts retained.
 b=0
 for i in range(4):
  d=[0]*4; f=0
  for k in range(1,4):
   f+=W[(i+k)%4];d[(i+k)%4]=min(f,sum(W)-f)
  assert max(d)<=12
  cyc=1
  # Drop largest edge comparison of this 4-vertex cycle; count via its remaining spanning path.
  for v in sorted(W)[:3]:cyc*=1+v # same-parity candidate count in interval [-v,+v]
  b+=cyc*prodq(aq(M-z) for z in d)
 return (M+1)**8*b
def prodq(items):
 x=Q(1)
 for y in items:x*=y
 return x
N=128
# Uniform ratio over every term, any shortest shift <=12. Same previous lab cutoff.
assert Q(N+2,N+1)**8*Q(4,N-10)**4<Q(1,2)
b=Q(648*2)*sum(n*local(N,arr)*small**(2-inn)*large**inn for (_,arr,inn),n in cc.items())
F=Q(73,56)**1296*Q(11,4)**11
e=0
while b*F*10**(e+1)<1:e+=1
m=0
while 12*b*F*10**(m+1)<1:m+=1
assert (e,m)==(339,338)

print(json.dumps(dict(per_plaquette=tot,total_support=648*sum(tot.values()),small_bessel_cap=float(small),large_bessel_cap=float(large),threshold=N,full_Z_tail_exp=e,native_marked_exp=m)))
