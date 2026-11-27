from pathlib import Path
import argparse,hashlib,io,json,sys,types
import numpy as np
P=argparse.ArgumentParser()
P.add_argument('--frozen',type=Path,required=True);P.add_argument('--field',type=Path,required=True)
P.add_argument('--anchors',type=Path,required=True)
a=P.parse_args()
def checked(path,dig):
 b=path.read_bytes()
 if hashlib.sha256(b).hexdigest()!=dig:raise ValueError(f'pin mismatch: {path}')
 return b
h={'wilson_gauge':'fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e','hermitian':'3acd0ccd95faa98a573c05b463e140453ea22a5877bffae565df560af04f0013','ward_sample':'888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'}
bs={k:checked(a.frozen/(k+'.py'),v) for k,v in h.items()}
fb=checked(a.field,'86409fbaf506a5d7e13a878cee713bf7631785331bec6e5dbdcef8f27c713049')
ab=checked(a.anchors,'7953ccdccd497f6a646e2db392fb6ec228658fe3aee83b815aa0b1506b1263d9')
for k,b in bs.items():
 m=types.ModuleType(k);m.__file__=str(a.frozen/(k+'.py'));sys.modules[k]=m;exec(compile(b,m.__file__,'exec'),m.__dict__)
from ward_sample import PROJECTORS
from wilson_gauge import geometry
# Inputs are exact binary64 dyadics; one nextafter at each primitive operation
# encloses exact real arithmetic under IEEE binary64 RN-even, no FMA assumed.
up=lambda v:np.nextafter(v,np.inf)
dn=lambda v:np.nextafter(v,-np.inf)
def pt(x):return (x,x)
def add(a,b):return dn(a[0]+b[0]),up(a[1]+b[1])
def neg(a):return -a[1],-a[0]
def sub(a,b):return add(a,neg(b))
def mul(a,b):
 cand=[x*y for x in a for y in b]
 return dn(np.minimum.reduce(cand)),up(np.maximum.reduce(cand))
def div(a,b):
 assert np.all(b[0]>0)
 cand=[x/y for x in a for y in b]
 return dn(np.minimum.reduce(cand)),up(np.maximum.reduce(cand))
def sm(seq):
 s=pt(0.)
 for x in seq:s=add(s,x)
 return s
def mx(a):return float(np.max(np.maximum(np.abs(a[0]),np.abs(a[1]))))
def absmax(a):return np.maximum(np.abs(a[0]),np.abs(a[1]))
def get(a,*ix):return tuple(t[ix] for t in a)
def col(a):return tuple(t[:,None] for t in a)
def maxfro(re,im,count):
 v=up(np.multiply(mx(re),mx(re)));w=up(np.multiply(mx(im),mx(im)))
 return float(up(np.sqrt(up(up(v+w)*count))))
def times(a,n):return mul(a,pt(float(n)))
u=np.load(io.BytesIO(fb),allow_pickle=False)
assert u.shape==(1296,4,4) and np.isfinite(u).all()
assert hashlib.sha256(np.ascontiguousarray(u,dtype='<f8').tobytes()).hexdigest()=='f4dfe913167fb602347fab4a075cc0e635a1828f8ac57e833af2c316688cbe5d'
xyz,fwd,bwd=geometry(6)
ul=[pt(u[:,:,j]) for j in range(4)]
n=sm(mul(x,x) for x in ul)
w,*v=ul
C=((pt(0.),neg(v[2]),v[1]),(v[2],pt(0.),neg(v[0])),(neg(v[1]),v[0],pt(0.)))
R={}
for i in range(3):
 for j in range(3):
  part=add(mul(v[i],v[j]),mul(w,C[i][j]))
  if i==j:part=add(part,mul(w,w))
  rr=div(times(part,2),n)
  if i==j:rr=sub(rr,pt(1.))
  R[i,j]=rr
def residual(x,m):
 den=add(pt(4.),m)
 bnd=[0.,0.]
 X=[x.real,x.imag]
 for s in range(4):
  for i in range(3):
   val=[mul(pt(X[k][:,s,i,:]),den) for k in range(2)]
   for a in range(4):
    for sign in (0,1):
     walk=(fwd if sign==0 else bwd)[:,a]
     for t in range(4):
      p=PROJECTORS[2*a+sign,s,t]
      assert p in (0,1,-1,.5,-.5,.5j,-.5j)
      if not p:continue
      for j in range(3):
       if sign==0:r=get(R[i,j],slice(None),a)
       else:r=get(R[j,i],walk,a)
       if a==0:
        seam=xyz[:,0]==(5 if sign==0 else 0)
        r=(np.where(seam,-r[1],r[0]),np.where(seam,-r[0],r[1]))
       for k in range(2):
        jj=k if p.real else 1-k
        coefficient=-(p.real if p.real else (-1 if k==0 else 1)*p.imag)
        val[k]=add(val[k],times(mul(col(r),pt(X[jj][walk,t,j,:])),coefficient))
   for k in range(2):
    if k==0:
     lo,hi=val[k];lo=lo.copy();hi=hi.copy()
     lo[0,3*s+i]=dn(lo[0,3*s+i]-1);hi[0,3*s+i]=up(hi[0,3*s+i]-1)
     val[k]=(lo,hi)
    bnd[k]=max(bnd[k],mx(val[k]))
 return maxfro(pt(bnd[0]),pt(bnd[1]),6**4*144),bnd
with np.load(io.BytesIO(ab),allow_pickle=False) as z:
 out=[]
 for k,d in zip(('minus','center','plus'),(2592,5184,None)):
  x=z[k]; assert x.shape==(1296,4,3,12) and np.isfinite(x).all()
  m=div(pt(-1.),pt(float(d))) if d is not None else pt(0.)
  rn,b=residual(x,m)
  assert rn<1e-10
  out.append(dict(node=k,residual_fro_upper=rn,component_abs_upper=b))

from ward_sample import GAMMA,BIVECTOR
from fractions import Fraction as F
def qmul_q(a,b):
 w,x,y,z=a; W,X,Y,Z=b
 return w*W-x*X-y*Y-z*Z, w*X+x*W+y*Z-z*Y, w*Y+y*W+z*X-x*Z, w*Z+z*W+x*Y-y*X
holo=[]
for x in np.flatnonzero(xyz[:,0]==0):
 q=(F(1),F(0),F(0),F(0))
 for j in range(6):
  q=qmul_q(q,tuple(F(float(t)) for t in u[x,0])); x=fwd[x,0]
 holo.append(q[0]**2/sum(t*t for t in q))
assert len(holo)==216 and min(holo)>F(1,36)
for matrices in [GAMMA,BIVECTOR]:
 assert all(z in (0,1,-1,1j,-1j) for z in matrices.flat)
 assert np.all(np.count_nonzero(matrices,axis=1)==1) and np.all(np.count_nonzero(matrices,axis=2)==1)

def cpt(x):return pt(np.real(x)),pt(np.imag(x))
def cadd(a,b):return add(a[0],b[0]),add(a[1],b[1])
def cmul(a,b):return sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))
def csum(x):
 s=cpt(0)
 for a in x:s=cadd(s,a)
 return s
def pos_sum_hi(v):
 a=np.ravel(v)
 while len(a)>1:
  n=len(a)//2;b=up(a[:2*n:2]+a[1:2*n:2]);a=np.r_[b,a[-1:]] if len(a)%2 else b
 return a[0]
def iq_norm(a):
 return (dn(np.sqrt(a[0])),up(np.sqrt(a[1])))
def hs_hi(real_imag_seq):
 sq=[]
 for r,i in real_imag_seq:
  x,y=absmax(r),absmax(i)
  sq.append(up(up(x*x)+up(y*y)))
 return float(up(np.sqrt(pos_sum_hi(np.concatenate([np.ravel(i) for i in sq])))))
U=[div(x,iq_norm(n)) for x in ul]
def qmul(a,b):
 w,x,y,z=a;W,X,Y,Z=b
 return (
 sub(sub(sub(mul(w,W),mul(x,X)),mul(y,Y)),mul(z,Z)),
 sub(add(add(mul(w,X),mul(x,W)),mul(y,Z)),mul(z,Y)),
 sub(add(add(mul(w,Y),mul(y,W)),mul(z,X)),mul(x,Z)),
 sub(add(add(mul(w,Z),mul(z,W)),mul(x,Y)),mul(y,X)))
from itertools import combinations,product
field=[]
for a,b in combinations(range(4),2):
 steps=[(a,1),(b,1),(a,-1),(b,-1)]; leaves=[]
 for j in range(4):
  x=np.arange(len(u));q=[pt(1.),pt(0.),pt(0.),pt(0.)]
  for direction,sign in steps[j:]+steps[:j]:
   if sign<0:x=bwd[x,direction]
   v=[get(y,x,direction) for y in U]
   if sign<0:v=[v[0]]+[neg(y) for y in v[1:]]
   q=qmul(q,v)
   if sign>0:x=fwd[x,direction]
  leaves.append(q)
 field.append([times(sm(l[i] for l in leaves),.5) for i in range(1,4)])
def sink_and_source(k):
 R={}
 for a,b,i in product(range(4),range(4),range(3)):
  mats=GAMMA[1:] if k==1 else BIVECTOR
  v=csum(cmul(cpt(p[a,b]),(field[j][i],pt(0.))) for j,p in enumerate(mats) if p[a,b])
  if k==2:v=cmul(v,cpt(GAMMA[0,b,b]))
  R[a,b,i]=v
 O={}
 for j,d,l in product(range(3),range(4),range(4)):
  O[j,d,l]=csum(cmul(cpt(p[d,l]),(get(field[i][j],0),pt(0.))) for i,p in enumerate(BIVECTOR) if p[d,l])
 return R,O
def channel(k,spin,xs):
 R,O=sink_and_source(k)
 M=GAMMA[0] if spin else np.eye(4)
 sums=[[] for _ in range(3)]; allcoef=[]
 for date,weight in (((2,1.),) if k==0 else ((1,-.5),(3,.5))):
  rows=xyz[:,0]==date
  for b,i,d,j in product(range(4),range(3),range(4),range(3)):
   C0=csum(cmul(cmul(tuple(get(v,rows) if np.ndim(v[0]) else v for v in R[a,b,i]),O[j,d,a]),cpt(-weight*M[a,a])) for a in range(4))
   # scalar zeros can occur; broadcast to a full slice for the norm summation
   C=tuple(tuple(np.broadcast_to(q,(int(rows.sum()),)) for q in v) for v in C0)
   allcoef.append(C)
   for m,x in enumerate(xs):
    q=cmul(C,cpt(x[rows,b,i,3*d+j]))
    sums[m].append(q[0])
   # The Ward proof says these channels are real; bound the real projection explicitly.
 return hs_hi(allcoef),[(float(dn(-pos_sum_hi(-np.concatenate([np.ravel(e[0]) for e in z])))),float(pos_sum_hi(np.concatenate([np.ravel(e[1]) for e in z])))) for z in sums]
with np.load(io.BytesIO(ab),allow_pickle=False) as z:
 xs=[z[k] for k in ('minus','center','plus')]
 y=cmul(cadd(cadd(cpt(xs[0]),cpt(xs[2])),cmul(cpt(xs[1]),cpt(-2.))),cpt(float(5184**2//2)))
 p2=hs_hi([y])
 assert p2<.541
 gamma=div(pt(5.),pt(7776.))
 h=div(pt(1.),pt(5184.))
 cub=div(times(mul(mul(h,h),h),2.),times(iq_norm(pt(3.)),3.))
 E=add(times(pt(max(x['residual_fro_upper'] for x in out)),1.25),mul(cub,pt(p2)))
 eu=div(E,gamma)
 box=[]; cn=[]
 for k,spin in product(range(3),range(2)):
  L,nodes=channel(k,spin,xs)
  m,c,p=nodes
  b=times(sub(p,m),.5)
  q=sub(times(add(m,p),.5),c)
  r=add(add(pt(mx(b)),pt(mx(q))),mul(pt(L),eu))[1]
  bounds=(float(dn(c[0]-r)),float(up(c[1]+r)))
  cn.append(dict(sink=('chi','T','S')[k],spin=spin,nodes=nodes,functional_fro_upper=L,whole_interval=bounds))
  box.append(bounds)
 C1,C2,T1,T2,S1,S2=box
 D=sub(mul(C1,T2),mul(C2,T1));B=sub(mul(T1,S2),mul(T2,S1))
 assert D[0]>0 and B[1]<0 and all(a*b>0 for a,b in box)
 print(json.dumps(dict(hard_ieee_rounding=True,exact_holonomy_abs_scalar_squared_min=str(min(holo)),residuals=out,p2_fro_upper=p2,resolvent_interp_error=eu[1],channels=cn,D=D,B=B),indent=2))

