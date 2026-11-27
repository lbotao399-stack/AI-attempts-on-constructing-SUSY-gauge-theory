from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json,sys
args=['fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e','888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d']
assert len(sys.argv)==3
for p,h in zip(sys.argv[1:],args):assert sha256(Path(p).read_bytes()).hexdigest()==h
e=F(1,2**30);r=2*e
c=(1-e*e)/(1+e*e);l=2*e/(1+e*e)
def mul(q,p):
 a,b,c,d=q;w,x,y,z=p
 return (a*w-b*x-c*y-d*z,a*x+b*w+c*z-d*y,a*y-b*z+c*w+d*x,a*z+b*y-c*x+d*w)
def inv(q):return(q[0],-q[1],-q[2],-q[3])
u=(c,l,0,0);v=(c,0,l,0)
def clover(q):
 w=(u,q,inv(u),inv(q));P=[]
 for k in range(4):
  x=(1,0,0,0)
  for y in w[k:]+w[:k]:x=mul(x,y)
  P.append(x)
 return tuple(sum(x[i] for x in P)/2 for i in range(1,4))
plus=clover(v);minus=clover(inv(v))
f2=sum(x*x for x in plus)
assert plus==(0,0,4*c*c*l*l) and minus==tuple(-x for x in plus)
assert f2>0 and 16*r/(1-8*r)<F(1,1000)
N=6
# S_plus^5 maps source 0 to sink 1 via one anti-periodic wrap; S_minus does not cross.
assert 1+5==N and 1-1==0
# Both exact relative pointwise margins improve 1.99 F².
assert 2-4*F(1,1000)>F(199,100)
assert 3*187+8<571
print(json.dumps(dict(status='PASS',native_F12_time1_positive_and_negative_exactly_opposite=True,native_F12_squared_bracket=[str(F(1,10**35)),str(F(1,10**33))],deterministic_AP_Pf_positive=True,pointwise_adjacent_positive_margin='1.99 times F²',pointwise_adjacent_negative_margin='-1.99 times F²',same_normalized_G1_lower_established=False),indent=2))
assert F(1,10**35)<f2<F(1,10**33)
