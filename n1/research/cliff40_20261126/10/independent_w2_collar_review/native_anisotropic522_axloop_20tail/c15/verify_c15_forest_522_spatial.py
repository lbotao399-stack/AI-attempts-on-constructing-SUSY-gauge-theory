from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from math import factorial,isqrt
import json,sys
p=Path(__file__).resolve().parent/'verify_c15_forest_522_blocks.py'
s=p.read_bytes()
assert sha256(s).hexdigest()==(p.parent/'blocks_sha.txt').read_text().strip()
D=json.loads((p.parent/'c15_forest_522_projection_bound.json').read_text())
if not '--arithmetic-only' in sys.argv:
 en={'__file__':str(p)}
 exec(compile(s,str(p),'exec'),en)
 def verify(x,y):
  if isinstance(y,dict):return all(verify(x[k],v) for k,v in y.items())
  if isinstance(y,list):return len(x)==len(y) and all(verify(a,b) for a,b in zip(x,y))
  return type(y) is int and x<=y
 assert verify(en['cert'],D)
SCALE=10**7
def ceil(x):return F((x*SCALE).__ceil__(),SCALE)
def floor(x):return F((x*SCALE).__floor__(),SCALE)
def es(x):
 assert x>=0 and x<150
 l,h=floor(x),ceil(x)
 y=sum(l**j/factorial(j) for j in range(149))
 z=sum(h**j/factorial(j) for j in range(149))
 return y,z+h**149/factorial(149)/(1-h/150)
def sqrt0(x):
 assert x>=0
 scale=10**8
 return F(isqrt((x*scale*scale).__floor__()),scale)
def sqrt1(x):
 a=sqrt0(x)
 return a if a*a==x else a+F(1,10**8)
def pol(s,a):
 z=s-a*a/4
 assert z>0
 return (a+sqrt1(a*a+12*z))/(2*z)
def radi(T):
 a=F(3)
 ds=F(110,1000)
 assert F(1,10)+2*row/ds<a
 c=40-2*T
 d=c-8
 z=pol(d,a)
 Delta=z*z/2*sqrt1(1+a*a)
 assert F(3)/(2*d)<=z*z/2
 root=[]
 for j in range(5):
  floor=48-8*j+j*8*c/(c+8)*(1-F(3)/(2*d))-2*T
  root.append(pol(floor,a+8*j*Delta))
 m0=(3+a*z)/(c+8-a*a/4)
 m1=4*m0/(d-a*a/4)
 b=8/d
 ang=2/(1+sqrt0(1-(8/c)**2))
 leaf=[m0]
 for r in root[1:]:
  leaf.append(m0+(m1+ang*b*b)*r*r+a*b*(m0*r+2*m1*r*r))
 return [[ceil(x) for x in leaf],[ceil(x*x) for x in root]]
def evalS(t):
 D= radi(t)
 U=sum(C[i][j]*D[i][j] for i in range(2) for j in range(5))
 H=[sum(G[i][j][k]*D[i][j] for i in range(2) for j in range(5)) for k in range(7)]
 return U,H
def qmgf(w):
 c=40-2*max(w[1:])
 assert c>8
 v=8*c/(c+8)*(1-F(3)/(2*(c-8)))
 root=6*v-2*w[0]
 assert 5*v-2*w[0]>0
 mr=3/root
 ml=F(3)/(c-8)+F(128)/(c-8)**2*mr
 return ceil(mr*w[0]+ml*sum(w[1:])),floor(min(c,root))
def cross(B, lower=False):
 d=2 if B>=2 else sqrt1(4*B*B*(1-B*B/4))
 dt=1-F(112,1000)*d
 r=2*F(156,1000)**2*d/(dt*F(110,1000))
 if lower:
  assert 0<r<1
  p=sum(r**j/(j+1) for j in range(99))+r**99/(100*(1-r))
 else:
  p=F(1) # one-sided exterior-power determinant upper; no mixed radii requirement
 k1=2*p/dt
 k2=4*p*F(445,1000)/(dt*F(110,1000))
 direct=2*p/(dt*F(110,1000))
 return ceil(k1),ceil(k2),ceil(direct)
def tail(s,a):
 assert s>=1
 return 7*sqrt1(s)*(a+1/(s*a))/(F(5,4)*(1-F(3)/(4*s)))/es(s*a*a/2)[0]
FILL=F(10**6)
C=[[F(x)/FILL for x in D[k]] for k in ('TSleaf','TSroot')]
G=[[[F(x)/FILL for x in row] for row in rr] for rr in D['G']]
f=[F(x)/FILL for x in D['T']]
ci,gi,row=(F(D[k])/FILL for k in ('local','localst','row'))
assert ci<F(19,1000) and gi<F(19,1000) and row<F(159,1000)
assert 4*6**4-1280-7-522==3375
assert es(2*8*6*3375*F(1,10**8))[1]<F(1005,1000)
h0,h1=F(102,1000)/F(776,1000),F(285,10000)/F(776,1000)
pref=es(h0+6*h1)[1]*F(115,100)*F(1278,1000)*F(1001,1000)*F(1005,1000)
# Actual q-bulk gate and strong spatial resolvent split.
B=F(65,100)
k1,k2,kd=cross(B)
assert k1<F(232,100) and k2<F(188,10)
u,z=F(1),F(3)
v1,v2=k1*k1/(4*u),k2*k2/(4*z)
m,g=evalS((u+z)*ci+v2*gi*B*B)
assert m<F(112,1000)
w=[v1*a+v2*b for a,b in zip(f,g)]
l,s=qmgf([2*a for a in w])
bulk=es((u+z)*m+l/2)[1]
# Large-angle contributions still integrated on original temporal tilted law.
tails=[]
for lo,hi,u in ((B,F(2),12),):
 _,_,k=cross(hi)
 v=k*k/(4*u)
 m1,_=evalS(u*ci)
 l,s=qmgf([v*a for a in f])
 tails.append(es(u*m1+l)[1]*tail(s,lo))
T=sum(tails)
# Guaranteed lower mass: use same original q-only strip minus exact high-angle tail.
cut=F(1005,1000)*tail(F(38),B)
assert cut<F(11,1000)
m,g=evalS(F(0))
k1,k2,_=cross(B,lower=True)
lo=[]
for root,leaf,p0 in ((F(140,1000),F(187,1000),F(345,1000)),(F(124,1000),F(151,1000),F(429,1000))):
 mul=p0/(p0-cut)
 dd=[(F(1006,1000)*a+F(1,1000))*mul for a in [root]+[leaf]*6]
 mm=F(1005,1000)*m
 Y=sum(a*b for a,b in zip(f,dd))
 V=F(1005,1000)*sum(a*b for a,b in zip(g,dd))
 lower=F(138,1000)+(F(1,10)+h0)*dd[0]+6*(F(1,10)+h1)*dd[1]+k1*sqrt1(mm*Y)+k2*sqrt1(mm*V)
 lo.append((p0-cut)/es(lower)[1]*F(1265,1000)/F(1001,1000))
A=pref*(F(757,1000)*bulk+T)
CC=pref*(F(810,1000)*bulk+T)
assert F(757,1000)**2>F(572,1000) and F(810,1000)**2>F(656,1000)
print('native 522 checks bulk, tails, q-weighted U0, lower',float(bulk),list(map(float,tails)),float(m),list(map(float,lo)),flush=True)
low=lo[0]/(lo[0]+CC); up=A/(A+lo[1])
print('rational interval enclosures',float(low),float(up),flush=True)
assert low>F(108,10000) and up<F(983,1000)
print('PASS 522 positively lifted, actual mixed spatial resolvent split: .0108<p<.983')
