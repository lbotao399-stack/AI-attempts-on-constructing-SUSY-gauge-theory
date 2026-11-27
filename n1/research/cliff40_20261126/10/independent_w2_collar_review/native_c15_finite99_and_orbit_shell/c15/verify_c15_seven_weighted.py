from pathlib import Path
import hashlib
from fractions import Fraction as F
from math import factorial
import numpy as np
d=Path(__file__).resolve().parent
def load(file,sha):
 p=d/file
 assert hashlib.sha256(p.read_bytes()).hexdigest()==sha
 en={}
 exec(compile(p.read_text(),p.name,'exec'),en)
 return en
for file,sha,sign in (
 ('verify_c15_star_projected_green.py','27c85a702bb2b82fa8e807a222f95d5544c0689061c2d9e3afd77b77e35cd238',1),
 ('verify_c15_star_projected_green0.py','acaf61e49075cbd790567342622cf7e707d13296cf74980a0100d68a3eb196b3',-1)):
 en=load(file,sha)
 n,err=(en[x] for x in ('scale','mat_err'))
 D=np.zeros((56,56),dtype=np.int64); R=D.copy();I=en['I']; ga=np.asarray(en['gam'][0].real,dtype='int64')
 for j in range(14):
  s=1 if j<7 else -1
  D[4*j:4*j+4,4*j:4*j+4]=I+s*ga; R[4*j:4*j+4,4*j:4*j+4]=I-s*ga
 G,H=en['Hr'],en['Hi']
 U=D@G@R;V=D@H@R
 A=U.T@U+V.T@V;B=U.T@V-V.T@U
 for j in range(7):
  cols=list(range(4*j,4*j+4))+list(range(4*(j+7),4*(j+7)+4))
  fro2=F(sum(int(A[c,c]) for c in cols),(4*n)**2)
  assert fro2+6*err+9*err**2<(F(34,1000) if j==0 else F(93,10000))
  i,l=4*j,4*(j+7)
  c=sign*F(int(np.trace(G[l:l+4,i:i+4]@(I-ga))+np.trace(G[i:i+4,l:l+4]@(I+ga))),2*n)
  assert 0<c-4*err<c+4*err<F(1,20)
 for _ in range(5):
  A,B=A@A-B@B,A@B+B@A
 assert int(np.trace(B))==0
 assert F(int(np.trace(A)),(4*n)**64)<(F(112,1000)-err)**64
# Angular path census with same original measure and all seven actual changed cells.
en=load('verify_c15_native_pair_event_k2.py','e19976b1fe9b295bab9fe4a056d5bf8a4c1a40d5c06732beec3c4d0d51391f68')
cut=((0,0,0),)+tuple(tuple(s%6 if i==a else 0 for i in range(3)) for a in range(3) for s in (-1,1))
Q=sum(en['edge'](c,a,x,True) for c,a in en['active'] for x in cut)
special=[(c,a) for c in en['css'] for a in range(4) if a==0 or (a==1 and c[2:]==(0,0))]
N=sum(en['edge'](c,a,x,True) for c,a in special for x in cut)
assert Q==F(14755981689971,605630340747)
assert N==F(6936963416263,605630340747)
assert 6*F(320,48)*(1-F(3,64))>38
assert F(3,32)+F(3,38)/24<F(1,10)
delta=F(1,512*43**8)
assert 3**288*(16*delta)**21<F(1,10**30)
rem=(F(102,1000)+6*F(279,10000))/(1-2*F(112,1000))
assert rem<F(348,1000) and F(7,10)+rem<F(105,100)
def explow(x):return sum(x**k/factorial(k) for k in range(30))
x=F(348,1000)
assert explow(x)+x**30/factorial(30)/(1-x/31)<F(142,100)
pmin,pmax=F(348,1000),F(5684,10000);cmin=1-pmax
sq=F(283,200); assert sq*sq>2
for pp,dd,cK,ul in ((pmin,F(537,1000),26,10600),(cmin,F(482,1000),34,10200)):
 assert dd*dd>F(1,10)/pp
 H=27-sq*Q*dd/2
 lw=F(20249,100000)*H-F(105,1000)/pp
 assert explow(lw)>cK
 att=(20-2*sq*N*dd)*(1-F(1,10**30)/pp)
 assert 11171*(1-att/50)<ul
aL=pmin*26; aU=pmax*F(142,100)*10600
cL=cmin*34; cU=(1-pmin)*F(142,100)*10200
assert aL/(aL+cU)>F(95,100000)
assert cL/(cL+aU)>F(171,100000)
need=99*cL/(pmax*F(142,100))
assert 1799<need<1800
print('PASS actual seven-star original weighted joint bounds and revised .99 threshold')
