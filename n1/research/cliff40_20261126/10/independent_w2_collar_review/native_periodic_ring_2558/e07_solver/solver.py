from pathlib import Path
from hashlib import sha256
import sys,json,time
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import lu_factor,lu_solve
legacy=Path(sys.argv[1]).resolve()
pins={'wilson_gauge.py':'fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e','ward_sample.py':'888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'}
for f,h in pins.items():assert sha256((legacy/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(legacy))
import wilson_gauge as wg
from ward_sample import GAMMA,BIVECTOR,PROJECTORS,shifts,hop
N=6;V=N**4;sh=(N,)*4
geo=wg.geometry(N);coord,fw,bw=geo
ix=lambda x:int(np.ravel_multi_index(x,sh))
qsite=ix((0,1,0,0));rsite=ix((1,1,0,0));source=ix((0,0,0,0));center=ix((0,1,1,0));mu=2;nu=3
ep=[qsite,int(fw[qsite,mu]),rsite,int(fw[rsite,mu])]
assert len(set(ep))==4
base=np.zeros((V,4,4));base[:,:,0]=1;base[center,nu,0]=-1
probe=base.copy()
probe[qsite,mu]=[0,0,0,1];probe[rsite,mu]=[0,0,0,1]
F,action=wg.curvature(probe,geo); Fflat,s0=wg.curvature(base,geo)
assert s0==12 and action==s0+8 and np.count_nonzero(Fflat)==0
assert not np.count_nonzero(F[:, :, :2])
src=F[source,:,2]
assert src.tolist()==[0,0,0,.5,0,0] # PLANES 01,02,03,12,13,23
F[:,:3,:]=0 # magnetic only; do not accidentally include temporal clovers at sink
dst=np.flatnonzero((coord[:,0]==1)&np.any(F[:,:,2]!=0,axis=1))
assert len(dst)>0
rowcoef=F[dst,:,2]
# Nontrivial direct native action check against the active fixed center staple.
p=np.array([.6,.8,0.,0.]);q=np.array([.8,0.,.6,0.]);u=base.copy();u[qsite,mu]=p;u[rsite,mu]=q
_, price=wg.curvature(u,geo)
assert abs(price-s0-(9-(3*p[0]+5*q[0]+np.sum(p*q))))<1e-12
# Free C D sign orientation is positive; for every spatial q,r temporal AP Wilson half-Laplacian alone >=.133.
# Whole factor forbidden/not used; exact Fourier small spin formula.
ps=np.stack(np.meshgrid(*(2*np.pi*np.arange(N)/N+(np.pi/N if a==0 else 0) for a in range(4)),indexing='ij'),axis=-1)
b=4-np.cos(ps).sum(axis=-1);ss=np.sin(ps);den=b*b+(ss*ss).sum(axis=-1)
mats=b[...,None,None]*np.eye(4)-1j*np.einsum('...a,aij->...ij',ss,GAMMA)
table=np.fft.ifftn(mats/den[...,None,None],axes=(0,1,2,3))
def block(xs,ys):
 out=np.empty((len(xs)*12,len(ys)*12),complex)
 for i,x in enumerate(xs):
  for j,y in enumerate(ys):
   d=coord[x]-coord[y];M=table[tuple(d%N)]*np.exp(1j*np.pi*d[0]/N)
   out[12*i:12*(i+1),12*j:12*(j+1)]=np.kron(M,np.eye(3))
 return out
GG=block(ep,ep);gES=block(ep,[source]);gDE=block(dst,ep);gDS=block(dst,[source])
Pminus=PROJECTORS[2*mu];Pplus=PROJECTORS[2*mu+1]
diag=np.eye(48)
cb=np.einsum('xp,pab->xab',rowcoef,BIVECTOR)
cs=np.einsum('p,pab->ab',src,BIVECTOR)
maxphase=0.;maxres=0.;mn=1e100;mx=-1e100
def value(q,r,validate=False):
 global maxphase,maxres,mn,mx
 uv=np.stack((q,r));R=wg.adjoint(uv)
 E=np.zeros((48,48),complex)
 for i,Rot in enumerate(R):
  k=i*24;a,b=slice(k,k+12),slice(k+12,k+24)
  dR=Rot-np.eye(3)
  E[a,b]=-np.kron(Pminus,dR);E[b,a]=-np.kron(Pplus,dR.T)
 M=diag+np.einsum("ij,jk->ik",GG,E,optimize=False)
 fac,piv=lu_factor(M,check_finite=True);Z=lu_solve((fac,piv),gES,check_finite=True);dd=np.diag(fac);aa=np.abs(dd);assert np.min(aa)>0;sgn=(-1)**np.count_nonzero(piv!=np.arange(len(piv)))*np.prod(dd/aa);L=np.log(aa).sum()
 maxphase=max(maxphase,float(abs(sgn-1)))
 maxres=max(maxres,float(np.max(abs(np.einsum("ij,jk->ik",M,Z,optimize=False)-gES))))
 F0=np.exp(L/2)
 G=(gDS-np.einsum("ij,jk->ik",gDE,np.einsum("ij,jk->ik",E,Z,optimize=False),optimize=False)).reshape(len(dst),4,3,4,3)
 left=np.einsum('xab,i->xaib',cb,r[1:])
 right=np.einsum('ab,i->iab',cs,q[1:])
 at=np.einsum('xaib,xbidj->adj',left,G,optimize=False)
 corr=-np.einsum('adj,jdb->ab',at,right)
 val=np.einsum('ab,ba->',GAMMA[0],corr)
 assert abs(val.imag)<1e-9
 val=float(val.real)
 if validate:
  uu=base.copy();uu[qsite,mu]=q;uu[rsite,mu]=r
  f_obs,_=wg.curvature(uu,geo)
  f_obs[:,:3,:]=0
  assert np.array_equal(f_obs[source],src[:,None]*q[None,1:]) or np.max(abs(f_obs[source]-src[:,None]*q[None,1:]))<1e-14
  assert np.max(abs(f_obs[dst]-rowcoef[:,:,None]*r[None,None,1:]))<1e-14
  g_all=block(list(range(V)),[source])-np.einsum('ij,jk->ik',block(list(range(V)),ep),np.einsum('ij,jk->ik',E,Z,optimize=False),optimize=False)
  g_all=g_all.reshape(V,4,3,12)
  walks,rots=shifts(uu,geo)
  residual=4*g_all+hop(g_all,walks,rots)
  residual[source]-=np.eye(12).reshape(4,3,12)
  full=float(np.max(np.abs(residual)))
  assert full<2e-14
  return F0,val,full
 mn=min(mn,val);mx=max(mx,val)
 return F0,val
# Exact identity: invariant exterior color groups allow quaternion q,r scalar and relative axis only.
def integrate(spec):
 orders=tuple(map(int,str(spec).split(',')));na,nb,nc=(orders*3 if len(orders)==1 else orders)
 ts=time.monotonic()
 def uquad(n):
  k=np.arange(1,n+1)*np.pi/(n+1);return np.cos(k),2*np.sin(k)**2/(n+1)
 xs,ws=uquad(na);ys,tsw=uquad(nb)
 zs,vs=leggauss(nc);vs=vs/2
 total=raw=0.;
 for a,wa in zip(xs,ws):
  x=np.sqrt(max(0.,1-a*a));q=np.array([a,0.,0.,x])
  for b,wb in zip(ys,tsw):
   y=np.sqrt(max(0.,1-b*b))
   for z,wz in zip(zs,vs):
    r=np.array([b,y*np.sqrt(max(0.,1-z*z)),0.,y*z])
    P,O=value(q,r);weight=wa*wb*wz*np.exp(8*(3*a+5*b+np.sum(q*r)-9))
    total+=weight*P;raw+=weight*P*O
 return dict(order=[na,nb,nc],nodes=na*nb*nc,W_times_P_relative=total,W_times_raw_mark_relative=raw,normalised_adjacent=raw/total,elapsed_seconds=round(time.monotonic()-ts,3))
full_entry_res=value(p,q,validate=True)[2]
out=[integrate(n) for n in sys.argv[2:]]
assert maxphase<1e-9 and maxres<1e-10
print(json.dumps(dict(status='NUMERIC_CONDITIONAL_ONLY',physical_N=6,beta=8,bare_m=0,center_exterior_fundamental_action=s0,active_staples=[3,5,1],free_fft=True,largest_dense_matrix=48,active_sink_sites=len(dst),max_det_phase_defect=maxphase,max_reduced_solve_entry_residual=maxres,independently_native_full_stencil_max_entry_residual=full_entry_res,observed_node_mark_interval=[mn,mx],integrals=out,adjacent_global_lower=False),indent=2))
