from fractions import Fraction as F
from itertools import combinations,product
from collections import Counter,deque
from pathlib import Path
from hashlib import sha256
p=Path(__file__).resolve().parent.parent/'legacy'
for name,h in [('ward_sample.py','888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'),('wilson_gauge.py','fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e')]:
 assert sha256((p/name).read_bytes()).hexdigest()==h
L=list(product(range(6),repeat=4)); dirs=list(combinations(range(4),2))
A={((2,0,0,0),3),((5,0,0,0),0),((4,3,0,0),3),
 ((0,3,3,3),3),((0,3,3,0),3),((0,3,0,3),3),((0,0,3,3),3),
 ((0,3,0,0),3),((0,0,3,0),3)}
q=((5,0,0,0),0); assert len(A)==9
def sh(z,d,s):
 x=list(z);x[d]=(x[d]+s)%6;return tuple(x)
def word(z,steps):
 ls=[]
 for a,d in steps:
  if d<0:z=sh(z,a,d)
  ls.append((z,a))
  if d>0:z=sh(z,a,d)
 return tuple(ls)
def plane(a,b):return ((a,1),(b,1),(a,-1),(b,-1))
marked=word(q[0],plane(0,3))
assert len({x for z,a in A for x in (z,sh(z,a,1))})==18
assert marked==(q,((0,0,0,0),3),((5,0,0,1),0),((5,0,0,0),3))
assert set(marked)&A=={q}
cnt=Counter(); inc=[]
for z in L:
 for a,b in dirs:
  x=set(word(z,plane(a,b)))&A
  if x:inc.append((z,a,b))
  assert len(x)<=1
  cnt.update(x)
assert len(inc)==54 and all(cnt[h]==6 for h in A)
Fsites=[x for x in L if x[0] in (2,3,4)]
ld=set()
for x in Fsites:
 for a,b in dirs:
  p=plane(a,b)
  for k in range(4):ld.update(word(x,p[k:]+p[:k]))
# Literal D4 transports and origin B0 purely magnetic clover.
ld.update((x,0)for x in L if x[0] in (2,3))
for a,b in combinations(range(1,4),2):
 p=plane(a,b)
 for k in range(4):ld.update(word((0,0,0,0),p[k:]+p[:k]))
assert q not in ld
# Spanning tree wholly in the genuine exterior. Allows independent periodic gauge coordinates.
root=(0,0,0,0); seen={root}; todo=deque([root]); tree=[]
while todo:
 x=todo.popleft()
 for a in range(4):
  for sig in (1,-1):
   y=sh(x,a,sig); edge=(x if sig>0 else y,a)
   if y not in seen and edge not in A:
    seen.add(y);todo.append(y);tree.append(edge)
assert len(seen)==1296 and len(set(tree))==1295 and not set(tree)&A
# Scalar exact outward estimates.
r=F(1,10**29); inv0=F(273,100); Z=F(29,100); pmax=(1+2*Z)**36
G=inv0+2*inv0**2/(1-2*Z); assert G<39
assert F(39)/(1-39*24*r)<40
dgop=39*24*40
assert (2*dgop+2*39)**2*12<260000**2
assert (2*39)**2*12<271**2 and (2*40)**2*12<278**2
assert 48**2*216<706**2 and 240**2*216<3530**2
S0=F(1,1000); Snear=F(1001,10**6)
assert S0+48*r<Snear
gmax=706*271*S0
dg=3530*278*Snear+706*260000*Snear+706*271*48
# 53 unmarked active incident Wilson terms. δw scalar ≤12r even after q reparam.
pw=F(8*53*12)
Llog=F(7776*39*24)/(1-39*24*r)+pw
assert Llog<7300000 
# H is the nonpositive Fourier coefficient projection error of F, so ||H||L1<=e^-4<.019.
assert sum(F(4**j) / __import__('math').factorial(j)for j in range(11))>F(1000,19)
eupper=1/(1-Llog*r)
lipN=pmax*F(19,1000)*(eupper*dg+gmax*Llog*eupper)
lipD=pmax*Llog*eupper
assert lipN<4*10**14 and lipD<F(104,100)*10**14
deltaN=4*10**14*r; deltaD=F(104,100)*10**14*r
Dmin,Dmax=F('.0022'),F('.0023')
M1=F('4.43108e-12')*Dmin
M2=F('1.43659e-11')*Dmin
assert min(M1,M2)>deltaN
a=(M1-deltaN)/(Dmax+deltaD); b=(M2-deltaN)/(Dmax+deltaD)
assert a>F('2.49e-12') and b>F('1.19e-11')
exterior=4*6**4-len(A); quotient=exterior-len(tree)
assert exterior==5175 and quotient==3880
print('geometry exact',len(inc),'active Wilson plaquettes, 53 unmarked; source ports',len(ld),'q absent',q not in ld,'original exterior',exterior,'tree quotient',quotient)
print('marked ordered AP plaquette',marked,'tree count',len(tree))
print('open chord r',r,'original base Green',float(G),'P_rel upper',float(pmax),'log joint Lipschitz',float(Llog))
print('safe Lipschitz N,D',float(lipN),float(lipD),'radius drift',float(deltaN),float(deltaD))
print('throughout patches: t1 strictly >',float(a),'and t2 strictly <',-float(b))
print('each Haar >= (r^3/24)^3880; true uncut AP >= (r^3/24)^3880 * exp(-124416) * 480^-7776 > 10^-493064')
print('not whole exterior, paired union sign not claimed')
