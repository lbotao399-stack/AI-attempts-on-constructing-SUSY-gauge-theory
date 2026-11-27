import hashlib,sys
from pathlib import Path
from itertools import product
import numpy as np
sys.path.insert(0,'/tmp/ward-n6-archived-pivot.wLryNq')
from gram import pt,add,sub,mul,div,neg,su
raw=Path('/tmp/ward-heavy-anchor-pins.kwAtUx/fields/810019.f64').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='b8c339e42c0087d88a859932f07a51ea9bd1dbbe42e4a2cae953893109d77733'
v=np.frombuffer(raw,dtype='<f8').reshape(6,6,6,6,4,4)
def sqrt(q):
 assert np.all(q[0]>0)
 return np.nextafter(np.sqrt(q[0]),-np.inf),np.nextafter(np.sqrt(q[1]),np.inf)
nr=sqrt(su(mul(pt(v[...,j]),pt(v[...,j])) for j in range(4)))
U=[div(pt(v[...,i]),nr) for i in range(4)]
X=np.array(list(product(range(-4,5),repeat=4))); n=len(X); zero=np.zeros_like(X)
one=[pt(np.full(n,float(i==0))) for i in range(4)]
def conj(q):return [q[0],*[neg(x) for x in q[1:]]]
def qm(a,b):
 p=lambda i,j:mul(a[i],b[j])
 return [sub(p(0,0),su(p(i,i) for i in (1,2,3))),
         add(add(p(0,1),p(1,0)),sub(p(2,3),p(3,2))),
         add(add(p(0,2),p(2,0)),sub(p(3,1),p(1,3))),
         add(add(p(0,3),p(3,0)),sub(p(1,2),p(2,1)))]
def path(st,end):
 a=one;p=st.copy()
 for d in range(4):
  for j in range(int(np.max(abs(end[:,d]-st[:,d])))):
   s=np.sign(end[:,d]-p[:,d]); p[s<0,d]-=1
   keys=tuple((p%6).T)+(d,)
   b=[]
   for i in range(4):
    lo,hi=[u[keys].copy() for u in U[i]]
    lo[s==0]=hi[s==0]=float(i==0)
    if i: lo[s<0],hi[s<0]=-hi[s<0].copy(),-lo[s<0].copy()
    b.append((lo,hi))
   a=qm(a,b);p[s>0,d]+=1
 return a
def isum(x):
 while len(x[0])>1:
    m=len(x[0])//2
    t=add((x[0][:2*m:2],x[1][:2*m:2]),(x[0][1:2*m:2],x[1][1:2*m:2]))
    if len(x[0])%2:t=tuple(np.append(t[k],x[k][-1]) for k in range(2))
    x=t
 return x[0][0],x[1][0]
weights=np.array([1,4,10,16,19,16,10,4,1],dtype=np.int64)
wp=np.prod(weights[X+4],axis=1)
assert int(wp.sum())==81**4==43046721
w=div(pt(wp.astype(float)),pt(float(81**4)))

def expb(x):
 assert np.max(np.maximum(abs(x[0]),abs(x[1])))<1.0001
 t=a=pt(1.)
 for k in range(1,21):
    t=div(mul(t,x),pt(float(k)));a=add(a,t)
 return add(a,(-1e-18,1e-18)) # e/21! < 1e-18, arguments <= 1+ interval roundoff

def root(x,alt):
 p=tuple(np.array(x)%6)
 if alt and p==(0,0,0,0):return np.array([0,1,0,0])
 if alt and p==(0,0,3,0):return np.array([0,-2,1,0])
 if near and p in ((0,3,3,0),(0,3,0,3)):return np.array([0,0,1,0])
 return np.zeros(4,dtype=int)
def factor(d,o,alt):
 a=zero+o;b=a.copy();b[:,d]+=3
 r0=root(a[0],alt);r1=root(b[0],alt)
 h0=qm(conj(path(a+r0,a)),path(a+r0,a+X));h1=qm(conj(path(b+r1,b)),path(b+r1,b+X))
 W=qm(qm(h0,path(a+X,b+X)),conj(h1))
 M=[isum(mul(w,c)) for c in W]
 r=sqrt(su(mul(c,c) for c in M))
 if r[0]>.5:return expb(div(M[0],r))
 assert r[1]<.5
 return isum(mul(w,expb(W[0])))

centers={(0,0,0,0),(0,3,0,0),(0,0,3,0)}
edges=[]; Xext=set()
for o in product((0,3),repeat=4):
 for d in range(4):
  e=tuple((x+3*(i==d))%6 for i,x in enumerate(o))
  if (o in centers)!=(e in centers):
   edges.append((d,np.array(o)))
   Xext.add(e if o in centers else o)
assert len(edges)==16
print('exterior vertices',sorted(Xext))
for side in ('before','after'):
 if side=='after':
  for i in range(4):
   for z in U[i]:z[0,0,0,0,1]=float(i==0)
 for near in (False,True):
  b=pt(1.)
  for j,o in edges:b=mul(b,div(factor(j,o,1),factor(j,o,0)))
  I=(1.05780480760,1.05780480763) if side=='before' else (.16996484452,.16996484453)
  r=mul(b,I)
  print(side,near,'boundary',tuple(map(float,b)),'conditional odds',tuple(map(float,r)))
  assert r[0]>1 or r[1]<1
