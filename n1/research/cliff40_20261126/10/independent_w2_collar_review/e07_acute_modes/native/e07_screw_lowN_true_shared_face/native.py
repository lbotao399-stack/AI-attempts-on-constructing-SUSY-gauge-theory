import argparse,json,time,sys
from pathlib import Path
from hashlib import sha256
import numpy as np
from scipy.special import roots_jacobi, iv, eval_chebyu
from scipy.linalg import eigh_tridiagonal,lu_factor,lu_solve,qr
arg=argparse.ArgumentParser();arg.add_argument('native',type=Path);a=arg.parse_args()
for name,sha in [('ward_sample.py','888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'),('wilson_gauge.py','fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e')]:
 assert sha256((a.native/name).read_bytes()).hexdigest()==sha
sys.path.insert(0,str(a.native.resolve()))
from ward_sample import GAMMA
from wilson_gauge import adjoint,curvature,PLANES
start=time.monotonic()
mm=lambda a,b:np.einsum("ij,jk->ik",a,b,optimize=False)
N=6;V=N**4;Vsp=N**3;x=np.indices((N,)*4).reshape(4,-1).T;ii=np.arange(V);m=-1/5184
def shift(k,s):
 y=x.copy();y[:,k]+=s;z,t=np.divmod(y[:,0],N);y[:,0]=t;y[:,1]+=z
 return np.ravel_multi_index((y%N).T,(N,)*4),1-2*(z%2)
plus,wp=np.stack([shift(i,1) for i in range(4)]).transpose(1,2,0)
minus,wm=np.stack([shift(i,-1) for i in range(4)]).transpose(1,2,0)
geo=x,plus,minus
p=(2*np.pi/N)*x.astype(float);p[:,0]+=(np.pi+p[:,1])/N
s=np.sin(p);A=m+np.sum(1-np.cos(p),axis=1)
sym=(A[:,None,None]*np.eye(4)-1j*np.einsum('vd,dij->vij',s,GAMMA))/(A*A+np.sum(s*s,axis=1))[:,None,None]
src=np.array([0,216,648]);end=plus[src,1]
# True doubled spin projectors, physical link orientation.
w,vec=np.linalg.eigh(GAMMA[1]); sp=[vec[:,w<0],vec[:,w>0]]
racc=np.stack([np.einsum('pq,vqk->vpk',GAMMA[1],sym)])
def raw_free(z):
 y=(4+m)*z.copy()
 for j in range(4):
  y-=np.einsum('ab,vbc->vac',(np.eye(4)-GAMMA[j])/2,z[plus[:,j]])*wp[:,j,None,None]
  y-=np.einsum('ab,vbc->vac',(np.eye(4)+GAMMA[j])/2,z[minus[:,j]])*wm[:,j,None,None]
 return y
ph=np.exp(1j*np.einsum("vi,pi->vp",x,p,optimize=False))
col=np.einsum('vp,pab->vab',ph,sym)/V
test=raw_free(col);target=np.zeros_like(test);target[0]=np.eye(4)
free_res=float(np.max(np.abs(test-target)));assert free_res<2e-12
# Original source includes all actual clover leaves, source origins and spatial sum.
defect=np.zeros((V,4,4));defect[:,:,0]=1
for t in [0,3]:
 d=np.ravel_multi_index((t,1,0,0),(N,)*4);defect[d,2,0]=-1
assert np.max(abs(adjoint(defect)-np.eye(3)))==0
bcase=[]
for t0 in [1,-1]:
 for t1 in [1,-1]:
  for t2 in [1,-1]:
   v=defect.copy()
   v[src,1,0]=[t0,t1,t2]
   Fm,W=curvature(v,geo); assert np.max(abs(Fm))==0
   bcase.append(7776-W-3*t0-5*t1-4*t2-t0*t1)
assert len(set(bcase))==1
Biv=np.array([GAMMA[i]@GAMMA[j] for i,j in PLANES])
def sources(t):
 out=[]
 for axis in range(3):
  u=defect.copy();u[src[t],1]=np.eye(4)[axis+1]
  F,_=curvature(u,geo);assert np.max(abs(F[(x[:,0]!=(0,1,3)[t]),3:]))==0
  out.append(np.einsum('vpa,pij->viaj',F[:,3:],Biv[3:]).reshape(V,12,4))
 return np.array(out)
b0,b3=sources(0),sources(2)
I=np.unique(np.concatenate([src,end,np.where(np.any(b0!=0,axis=(0,2,3)))[0],np.where(np.any(b3!=0,axis=(0,2,3)))[0]]))
Lsite=len(I);ph=ph[I]
G0=np.einsum('ip,jp,pab->ijab',ph,ph.conj(),sym,optimize=True)/V
G0=np.einsum('ijab,cd->iacjbd',G0,np.eye(3)).reshape(12*Lsite,12*Lsite)
B0=b0[:,I].reshape(3,12*Lsite,4)
B3=b3[:,I].transpose(0,3,1,2).reshape(3,4,12*Lsite)
L=np.zeros((12*Lsite,36),complex);RR=L.copy()
for k in range(3):
 for w,(u,v) in enumerate([(src[k],end[k]),(end[k],src[k])]):
  i=np.searchsorted(I,u);j=np.searchsorted(I,v)
  cols=slice(12*k+6*w,12*k+6*w+6)
  L[12*i:12*i+12,cols]=np.kron(sp[w],np.eye(3))
  RR[12*j:12*j+12,cols]=np.kron(sp[w],np.eye(3))
K=mm(mm(RR.conj().T,G0),L)
R0=np.stack([mm(mm(RR.conj().T,G0),b) for b in B0])
L3=np.stack([mm(mm(b,G0),L) for b in B3])
base=np.array([[mm(mm(b,G0),c) for c in B0] for b in B3])
worst=0.
def observe(q,s,r):
 global worst
 h=adjoint(np.stack([q,s,r]))-np.eye(3); D=np.zeros((36,36),complex)
 for k in range(3):
  b=np.kron(np.eye(2),-h[k]);D[12*k:12*k+6,12*k:12*k+6]=b
  D[12*k+6:12*k+12,12*k+6:12*k+12]=b.T
 lu,piv=lu_factor(np.eye(36)+mm(D,K))
 d=np.prod(np.diag(lu))*(-1)**np.count_nonzero(piv!=np.arange(36))
 worst=max(worst,abs(d.imag)/max(1,abs(d.real)))
 assert d.real>0 and abs(d.imag)<1e-8*max(1,abs(d.real))
 v,w=q[1:],r[1:]
 R=np.einsum('a,aij->ij',v,R0); LL=np.einsum('a,aij->ij',w,L3)
 G=np.einsum('a,b,abij->ij',w,v,base)-mm(LL,lu_solve((lu,piv),mm(D,R)))
 mark=-np.trace(mm(GAMMA[0],G)).real/Vsp
 pf=np.sqrt(d.real)
 return np.array([pf,pf*mark])
def tilted(t,n):
 # Numerical positive Gaussian rule via Lanczos on a high-order base Jacobi rule.
 z,w=roots_jacobi(160,.5,.5);w*=np.exp(t*(z-1))
 V=[];alpha=[];beta=[];v=np.sqrt(w/w.sum())
 for i in range(n):
  V.append(v);f=z*v;a=np.dot(v,f);alpha.append(a)
  for u in V:f-=u*np.dot(u,f)
  if i+1<n:b=np.linalg.norm(f);beta.append(b);v=f/b
 s,e=eigh_tridiagonal(alpha,beta)
 return s,e[0]**2
d=(1+np.sqrt(5))/2;vv=[]
for j in range(3):
 for i in [-1,1]:
  for k in [-1,1]:
   vv.append(np.roll([0,i,k*d],j))
vv=np.array(vv)/np.sqrt(1+d*d)
rs,rw=tilted(32,3)
rn=[(np.r_[z,np.sqrt(1-z*z)*v],w/12) for z,w in zip(rs,rw) for v in vv]
def qs(x,y,z):
 return np.array([x,np.sqrt(1-x*x),0,0]),np.array([y,np.sqrt(1-y*y)*z,np.sqrt(1-y*y)*np.sqrt(1-z*z),0])
def randless(x,y,z):
 u,v=qs(x,y,z);return sum(w*observe(u,v,r) for r,w in rn)
from itertools import product
exps=[(i,j,k) for k in range(5) for i in range(6-k) for j in range(5-k)]
assert len(exps)==70
def features(a):
 x,y,z=np.asarray(a).T
 c=np.sqrt(1-x*x)*np.sqrt(1-y*y)*z
 return np.stack([x**i*y**j*c**k for i,j,k in exps],axis=-1)
pts=np.array(list(product(np.linspace(-.9,.9,9),np.linspace(-.9,.9,9),np.linspace(-1,1,9))))
B=features(pts);_,_,ix=qr((B/np.linalg.norm(B,axis=0)).T,pivoting=True)
seq=ix[:70]; val=np.array([randless(*q) for q in pts[seq]])
coef=np.linalg.solve(B[seq],val)
holds=ix[75:110]
rel=np.array([randless(*q) for q in pts[holds]])-mm(B[holds],coef)
ere=np.max(np.abs(rel),axis=0)
assert ere[0]<1e-7 and ere[1]<1e-7
def integ(n):
 if n=='reference':
  X,wx=tilted(24,40);Y,wy=tilted(40,40);Z,wz=np.polynomial.legendre.leggauss(40)
 else:
  X,wx=tilted(24,(n+6)//2);Y,wy=tilted(40,(n+5)//2)
  Z,wz=np.polynomial.legendre.leggauss((n+5)//2)
 a,b,c=np.meshgrid(X,Y,Z,indexing='ij'); nodes=np.stack([a.ravel(),b.ravel(),c.ravel()],axis=-1)
 cross=a*b+np.sqrt(1-a*a)*np.sqrt(1-b*b)*c
 wt=wx[:,None,None]*wy[None,:,None]*wz[None,None,:]/2
 kern=np.exp(8*cross) if n=='reference' else sum((i+1)*iv(i+1,8)/4*eval_chebyu(i,cross) for i in range(n+1))
 out=np.einsum("v,vi->i",(wt*kern).ravel(),mm(features(nodes),coef))
 return dict(pair_nodes=int(a.size),unmarked=float(out[0]),raw_marked=float(out[1]),conditional_ratio=float(out[1]/out[0]))
print(json.dumps(dict(actual_native_mass=m,physical_free_odd_screw_residual=free_res,port_rank=36,support_sites=Lsite,native_physical_port_evals=(70+35)*36,actual_signed_pf_orientation_abs_imag_relative=worst,coefficient_powers=len(exps),fit_condition=float(np.linalg.cond(B[seq])),absolute_holdout_error=list(ere),raw_coef_L1=list(np.sum(abs(coef),axis=0)),actual_weighted_L1_numeric=list(np.einsum('i,ij->j',np.array([3**k for i,j,k in exps]),abs(coef))),conditional_contraction={str(n):integ(n) for n in [8,12,24,'reference']},status='FLOATING_NUMERICAL_LOCAL_ONLY',actual_central_defect_staples=[24,40,32],seconds=time.monotonic()-start)))
