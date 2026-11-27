from pathlib import Path
import hashlib
from fractions import Fraction as F
from math import factorial
from itertools import product,combinations
p=Path(__file__).resolve().parent/'verify_c15_native_pair_event_k2.py'
assert hashlib.sha256(p.read_bytes()).hexdigest()=='e19976b1fe9b295bab9fe4a056d5bf8a4c1a40d5c06732beec3c4d0d51391f68'
en={};exec(compile(p.read_text(),p.name,'exec'),en)
cut=((0,0,0),)+tuple(tuple(s%6 if i==a else 0 for i in range(3)) for a in range(3) for s in (-1,1))
N0=sum(en['edge'](c,0,cut[0],True) for c in en['css'])
N1=sum(en['edge'](c,0,x,True) for c in en['css'] for x in cut[1:])
assert N0==F(2519509397,830768643) and N1==F(395682950,92307627)
def mask(u,k): return u^(1<<k)
white=[x for x in range(16) if x.bit_count()%2==0]
T={};W=[]
for x,y in combinations(white,2):
 dif=x^y
 if dif.bit_count()!=2 or not(dif&1):continue
 common={mask(x,k) for k in range(4)}&{mask(y,k) for k in range(4)}
 assert len(common)==2
 V=[]
 for b in common:
  hs=[w for w in (x,y) if w^b==1]
  assert len(hs)==1
  e=tuple(sorted((b,hs[0])))
  T[e]=T.get(e,0)+1
  V.append(e)
 assert len(set(V))==2
 W.append(V)
assert len(W)==12 and len(T)==8 and set(T.values())=={3}
a=F(17,200); z=F(693147180559,10**12)
zu=F(693147180560,10**12);t0=16*a*zu**2
assert t0<F(654,1000)
# Z(s)≤exp(s²/8), exact elementary upper gives <9/8.
x=t0*t0/8
assert 1/(1-x)<F(9,8)
k=6*(4*a*z*z)**2/9
g=a*z*z+k
r=32*g
expL=sum(r**j/factorial(j) for j in range(24))
assert (1-1/expL)/32>F(2645,100000)
sq=F(283,200)
for d0,d1,minimum,U in ((F(388,1000),F(432,1000),F(7429,1000),8980),(F(352,1000),F(388,1000),F(8272,1000),8730)):
 assert (16-2*sq*(N0*d0+N1*d1))*(1-F(1,10**30)/F(348,1000))>minimum
 assert 11171*(1-F(2645,100000)*minimum)<U
al=F(348,1000)*46;cl=F(4316,10000)*55
au=F(5684,10000)*F(142,100)*8980
cu=F(652,1000)*F(142,100)*8730
assert al/(al+cu)>F(197,100000) and cl/(cl+au)>F(326,100000)
print('PASS actual original off-diagonal temporal graph comparison and improved native seven-star bounds')
