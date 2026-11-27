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
 if n!=4:val+=F(3888*w,n*400**n)
 nxt=defaultdict(int)
 for (s,d),c in ways.items():
  for j in range(6):
   if j!=d^1:nxt[shift(s,j),j]+=c*(100 if j==d else 71)
 ways=nxt
val+=1296*F(3,4)**51/(51*F(1,4))
assert F(71,100)**2>F(1,2)
assert val<F(4248,1000)
lo=F(5514,1000); hi=F(8045,1000)
assert F(648,512)+val<lo and F(3*648,512)+val<hi
# Exact Clifford trace: Gaussian integer matrices scaled only by factors of two.
import numpy as np
p=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],dtype=complex)
G=[np.block([[np.zeros((2,2)),1j*x],[-1j*x,np.zeros((2,2))]]) for x in p]
for a,b in itertools.combinations(G,2):
 assert np.array_equal(a@b,-b@a)
 for sa,sb in itertools.product((-1,1),repeat=2):
  C=[(np.eye(4)+s*z)/2 for s,z in ((sa,a),(sb,b),(-sa,a),(-sb,b))]
  assert np.trace(C[0]@C[1]@C[2]@C[3])==-.5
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
bound=sp+temporal+nden-1298*entropy-2*(lo+hi)
assert bound>F(4133,100)
assert 3*bound>F(12399,100)
adjlo=small(bes(3,trial)[0]/bes(1,trial)[1])
numerator_vacuum_mean_lower=F(3,512)*sum(n*adjlo**k for k,n in enumerate(freq))-val
bound2=sp+temporal+nden-1298*entropy+2*numerator_vacuum_mean_lower-2*hi
assert bound2>F(4982,100)
assert 3*bound2>F(14948,100)
print(json.dumps({"native_F00_log_lower":-float(lo),"native_F00_log_upper":float(hi),"higher_loop_tail":float(val),"actual_native_log_C2_strict_lower_pointwise_only":41.33,"actual_native_log_C6_strict_lower_pointwise_only":123.99,"actual_adjoint_trial_vacuum_log_lower":float(numerator_vacuum_mean_lower),"actual_native_log_C2_strict_lower_with_vacuum_mean":49.82,"actual_native_log_C6_strict_lower_with_vacuum_mean":149.48,"outward_lower_C2_display":float(bound2),"outward_lower_C6_display":float(3*bound2),"current_scalar_heat_sufficient_upper":120.501326048,"scope":"actual linked scalar C6, not native fermionic full AP pressure"}))
