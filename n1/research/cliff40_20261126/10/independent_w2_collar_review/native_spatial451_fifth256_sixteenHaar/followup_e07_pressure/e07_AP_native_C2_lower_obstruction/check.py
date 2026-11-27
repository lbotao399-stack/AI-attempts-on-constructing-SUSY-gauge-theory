from fractions import Fraction as F
from math import factorial
import itertools,json
from collections import defaultdict
L=6;root=(0,0,0)
dirs=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
shift=lambda x,d:tuple((a+b)%6 for a,b in zip(x,dirs[d]))
ways={(shift(root,0),0):1}; val=F(0)
for n in range(1,51):
 w=sum(c*(100 if d==0 else 71) for (s,d),c in ways.items() if s==root and d!=1)
 if n<4: assert w==0
 val+=F(3888*w,n*400**n)
 nxt=defaultdict(int)
 for (s,d),c in ways.items():
  for j in range(6):
   if j!=d^1:nxt[shift(s,j),j]+=c*(100 if j==d else 71)
 ways=nxt
val+=1296*F(3,4)**51/(51*F(1,4))
assert F(71,100)**2>F(1,2)
assert val<F(8107,1000)
# True N6 axial gauge count and triangular elimination certificate.
sites=list(itertools.product(range(6),repeat=3))
def up(x,a):return shift(x,2*a)
def face(x,a,b):
 return frozenset(((*x,a),(*x,b),(*up(x,a),b),(*up(x,b),a)))
allp=[face(x,a,b) for x in sites for a,b in ((0,1),(0,2),(1,2))]
tree={(x,y,z,0) for x,y,z in sites if x<5}|{(0,y,z,1) for y,z in itertools.product(range(6),repeat=2) if y<5}|{(0,0,z,2) for z in range(5)}
A=[face((x,y,z),0,b) for x,y,z in sites if x<5 for b in (1,2)]
B=[face((0,y,z),1,2) for y,z in itertools.product(range(6),repeat=2) if y<5]
W1=[face((5,y,z),0,1) for y,z in itertools.product(range(6),repeat=2) if y<5]+[face((5,0,z),0,2) for z in range(5)]
W2=[face((0,5,z),1,2) for z in range(5)]
Fset=set(A+B+W1+W2)
assert len(Fset)==430 and len(tree)==215 and len(allp)==648
# Each selected face is removed by a raw link absent from every other remaining face.
R=set(Fset);selected_order=[]
for allowed in [
 {(5,y,z,0) for y,z in itertools.product(range(6),repeat=2)},
 {(x,y,z,b) for x,y,z in sites if x>0 for b in (1,2)},
 {(0,5,z,1) for z in range(6)},
 {(0,y,z,2) for y,z in itertools.product(range(6),repeat=2) if y>0}]:
 while True:
  counts=defaultdict(list)
  for f in R:
   for e in f&allowed:counts[e].append(f)
  keys=[x for x,y in counts.items() if len(y)==1]
  if not keys:break
  e=min(keys); assert e not in tree
  f=counts[e][0];selected_order.append(e);R.remove(f)
assert not R and len(set(selected_order))==430
freq=[sum(len(p-tree)==i for p in allp) for i in range(5)]
assert freq==[0,40,350,40,218]
def bes(n,t):
 x=t/2;base=x**n/F(factorial(n));s=base
 kmax=170
 for k in range(1,kmax):
  base=base*x*x/F(k*(k+n));s+=base
 next=base*x*x/F(kmax*(kmax+n));ratio=x*x/F((kmax+1)*(kmax+1+n))
 assert ratio<1
 return s,s+next/(1-ratio)
def small(x):
 # downward/upward dyadic conversion keeping exact rationals small through log.
 Q=1<<110
 return F((x*Q).numerator//(x*Q).denominator,Q)
def lognear(x):
 assert 1<=x<=2
 y=(x-1)/(x+1); K=65
 s=2*sum(y**(2*k+1)/F(2*k+1) for k in range(K))
 return s,s+2*y**(2*K+1)/(F(2*K+1)*(1-y*y))
L2=lognear(F(2))
def logint(x):
 assert x>=1
 e=0
 while x>2:x/=2;e+=1
 a,b=lognear(x)
 return e*L2[0]+a,e*L2[1]+b
def logZ(t):
 a,b=bes(1,t)
 lo=small(2*a/t); hi=small(2*b/t)+F(1,1<<110)
 return logint(lo)[0],logint(hi)[1]
trial=F(44); beta=F(8); phi=F(2592,215)
a,b=bes(2,trial);c,d=bes(1,trial)
alo=small(a/d); ahi=small(b/c)+F(1,1<<110)
log44=logZ(trial);log8=logZ(beta);logstar=logZ(phi)
entropy=trial*ahi-log44[0]
sp=16*(sum(m*alo**k for k,m in enumerate(freq))-648)
temporal=16*(215*alo**2+433*alo**4)-1296*log8[1]
nden=2*430*(phi-logstar[1])
bound=sp+temporal+nden-1298*entropy-F(4*8107,1000)
assert bound>36
print(json.dumps({'actual_log_C2_lower_exact_decimal':36,'outward_log_C2_lower_display':float(bound),'actual_C2_test_threshold':32.1671,'native_F00_abs_log_cap':8.107,'computed_F00_path_margin':float(val),'actual_Haar_independent_plaquettes':len(Fset),'native_free_plaquette_edge_frequency':freq,'trial_beta_each':44,'critical_components_display':[float(x) for x in [sp,temporal,nden,-1298*entropy,-F(4*8107,1000)]],'scope':'original paired normalized scalar C2, no C6 or G1 conclusion'}))

