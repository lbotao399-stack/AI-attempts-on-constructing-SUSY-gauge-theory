from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
from hashlib import sha256
assert sha256(Path('check.py').read_bytes()).hexdigest()==dict((f,h)for h,f in (x.split()for x in Path('SHA256SUMS').read_text().splitlines()))['check.py']
def ap(v,i):
 k,j=divmod(i,len(v))
 return (-1 if k%2 else 1)*v[j]
def D(a,v):
 return [(ap(v,j-1)-v[j])/(2*a)for j in range(len(v))]
def g(a,v):
 return [(ap(v,j+1)-v[j])/a for j in range(len(v))]
def B(v,l):
 assert len(v)%l==0
 return [sum(v[i:i+l],F(0))/l for i in range(0,len(v),l)]
def L(v,l):
 return [((l-k)*x+k*ap(v,j+1))/l for j,x in enumerate(v) for k in range(l)]
def ip(a,v,w):
 return a*sum(x*y for x,y in zip(v,w))
def norm(a,w):
 return a*sum(map(abs,w))
a=F(1,60)
d={}
for l in (2,3,4,5,6):
 count=0
 for i,j in product(range(5),range(5*l)):
  u=[F(k==i)for k in range(5)];v=[F(k==j)for k in range(5*l)]
  h=a*l
  assert ip(a,L(u,l),D(a,v))==ip(a/2,g(a,L(u,l)),v)==ip(h,u,D(h,B(v,l)))
  assert g(a,L(u,l))==[w for w in g(h,u) for _ in range(l)]
  count+=1
 d[l]=count
eta=[F(1),F(0),F(0),F(0),F(1)]
bad=[F(0)]*12+[F(1),F(-2),F(1)]
assert L(eta,3)[-2:]==[F(1,3),F(-1,3)]
assert ip(a,L(eta,3),D(a,bad))==0 and ip(a*3,eta,D(a*3,bad[::3]))==F(-1)
# ARBITRARY odd ratio followed by even ratio, exact normalized orientation.
u=[F(3),F(1),F(-2),F(5),F(-2)]
f=[F((k*k)%29-10,k%7+1) for k in range(30)]
h1=a*3; h2=a*6
f1=[F((k+3)%8-6)for k in range(10)];f2=[F(3),F(5),F(-2),F(1),F(-4)]
def minus(v,w):return [x-y for x,y in zip(v,w)]
E1=minus(f1,B(f,3));E2=minus(f2,B(f1,2))
assert L(L(u,2),3)==L(u,6) and B(B(f,3),2)==B(f,6)
assert minus(f2,B(f,6))==[x+y for x,y in zip(E2,B(E1,2))]
delta=ip(h2,u,D(h2,f2))-ip(a,L(u,6),D(a,f))
gmax=max(map(abs,g(h2,u)))
bound=gmax*(norm(h1,E1)+norm(h2,E2))/2
assert abs(delta)<=bound
print(json.dumps(dict(status='EXACT_ADJACENT_AND_TELESCOPING_AP_TRANSPORT_ALGEBRA_ONLY',tested_basis_pairs_by_ratio=d,
 ap_last_midpoints=['1/3','-1/3'],wrong_decimation='-1',right_average='0',
 mixed_ratio_3_then_2_delta=str(delta),mixed_ratio_bound=str(bound),not_a_physical_supplier=True)))
