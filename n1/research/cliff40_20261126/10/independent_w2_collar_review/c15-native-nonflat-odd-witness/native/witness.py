from pathlib import Path
from fractions import Fraction as F
src=Path(__file__).with_name('native_six_rhs.py').read_text().split('for k in (0,1,2,3):')[0]
start=src.index(' raw=np.broadcast_to'); end=src.index(' U=raw*ap',start)
src=src[:start]+' raw=field(k)\n'+src[end:]
exec(compile(src,'native_six_rhs.py','exec'))
from math import isqrt
from collections import defaultdict
edges=[
 ((1,0,0,0),0,0,1),((1,1,0,0),0,1,-1),
 ((0,1,0,0),1,1,1),((0,1,1,0),1,2,1),
 ((0,0,1,0),2,2,1),((0,0,1,1),2,0,-1),
 ((0,0,0,1),3,0,-1),((1,0,0,1),3,2,1),
 ((4,0,0,0),0,1,1),((0,4,0,0),1,2,-1),
 ((0,0,4,0),2,0,1),((0,0,0,4),3,1,1),
]
def field(k):
 raw=np.broadcast_to(np.eye(3),(4,N,3,3)).copy()
 for x,a,c,sg in edges:
  assert x[a] in (1,4)
  u=rot(c,sg*.5)
  if k:
   z=list(x);z[3]=(-z[3]-(a==3))%6;x=tuple(z)
   if a==3:u=u.T
  raw[a,ix(x)]=u
 return raw
dd=2**45
def pair(v,n=1): return tuple(np.rint(w*n).astype(np.int64) for w in (v.real,v.imag))
def ge(M,x):
 ar,ai=M;xr,xi=x
 def mv(a,b):return np.einsum('ij,xjcr->xicr',a,b,optimize=False)
 return mv(ar,xr)-mv(ai,xi),mv(ar,xi)+mv(ai,xr)
def color(M,x):return tuple(np.einsum('xij,xsjr->xsir',M,z,optimize=False) for z in x)
apq=np.ones((16,81),dtype=np.int64)
for ci,c in enumerate(cp):
 for oi,o in enumerate(offs):
  if c[0]==0 and o[0]==-1:apq[ci,oi]=-1
def exact(k):
 Q,Qt,L,Ld=model(k)
 Y=np.zeros((16,4,3,12),dtype=complex);Y[0]=np.eye(12).reshape(4,3,12)
 rhs=Qt(Y)
 Z=[]
 op=LinearOperator((N*12,N*12),matvec=lambda v:L(v.reshape(N,4,3,1)).ravel(),dtype=complex)
 for b in rhs.transpose(3,0,1,2):
  x,info=bicgstab(op,b.ravel(),rtol=1e-13,atol=0,maxiter=200)
  assert info==0 and np.isfinite(x).all()
  Z.append(x.reshape(N,4,3))
 x=pair(np.stack(Z,axis=-1),dd)
 assert max(np.max(abs(z)) for z in x)<2*dd
 limit=2**63-1
 def maxabs(a):return int(np.max(abs(a)))
 assert all(25*10367*maxabs(z)<limit for z in x)
 W=[25*10367*z for z in x]
 R=np.broadcast_to(25*np.eye(3,dtype=np.int64),(4,N,3,3)).copy()
 for site,axis,c,sg in edges:
  e=np.eye(3,dtype=np.int64)[c]
  H=np.array([[0,-e[2],e[1]],[e[2],0,-e[0]],[-e[1],e[0],0]])
  T=25*np.eye(3,dtype=np.int64)+24*sg*H+32*(H@H)
  if k:
   z=list(site);z[3]=(-z[3]-(axis==3))%6;site=tuple(z)
   if axis==3:T=T.T
  R[axis,ix(site)]=T
 assert np.max(abs(R-25*field(k)))<1e-12
 U=R*ap[:,:,None,None].astype(np.int64)
 assert 1296*2*3*25*max(map(maxabs,x))*4<limit
 for d in range(4):
  for pp,de,R in [(minus[d],dest[d],U[d]),(plus[d],prev[d],U[d,prev[d]].transpose(0,2,1))]:
   val=ge(pair(pp,2),color(R,tuple(z[de] for z in x)))
   for j,v in enumerate(val):
    assert maxabs(W[j])+1296*maxabs(v)<limit;W[j]-=1296*v
 for j,z in enumerate(x):
  sf=np.sum(apq[:,:,None,None,None]*z[ids],axis=1)
  b=np.empty_like(z);b[ids]=apq[:,:,None,None,None]*sf[:,None,:,:,:]
  assert maxabs(W[j])+25*32*maxabs(b)<limit;W[j]+=25*32*b
 r=25*288*dd*np.rint(rhs.real*9).astype(np.int64)
 assert maxabs(W[0])+maxabs(r)<limit;W[0]-=r
 assert np.max(abs(rhs.real*9-np.rint(rhs.real*9)))<1e-11 and not rhs.imag.any()
 res=sum(int(v)*int(v) for w in W for v in w.flat)
 assert res*10**20<(2592*25*dd)**2
 Bx=tuple((apq[0,:,None,None,None]*w[ids[0]]).sum(0).reshape(12,12) for w in x)
 G=np.kron(g5,np.eye(3)); Gx=pair(G)
 n=int(np.trace(Gx[0]@Bx[0]-Gx[1]@Bx[1]))
 i=int(np.trace(Gx[0]@Bx[1]+Gx[1]@Bx[0]))
 assert abs(i)*10**9<36*dd
 u=F(-n,36*dd);err=F(2,10**10) # sqrt12/(4g)*1e-10 <2e-10
 print('mirror' if k else 'physical', 'directed U',float(u-err),float(u+err),'exact center',u,flush=True)
 return u,err
u,err=exact(0);v,evt=exact(1)
assert abs(u+v)<2*err
assert abs(u)>err
lo,hi=(abs(u)-err)**2,(abs(u)+err)**2
print('exact invariant pair EU²',float(lo),float(hi))
