from pathlib import Path
from hashlib import sha256
import sys, argparse, contextlib,io
import numpy as np
from scipy.integrate import cumulative_trapezoid
from scipy.linalg import lu_factor,lu_solve
from scipy.stats import qmc
from math import pi
import json,time
arg=argparse.ArgumentParser();arg.add_argument('base',type=Path);arg.add_argument('legacy');arg.add_argument('--pow2',type=int,default=12);arg.add_argument('--radial',action='store_true');a=arg.parse_args()
assert sha256(a.base.read_bytes()).hexdigest()=='c129963c5b9c737ee5c83c7c5b28647f9a0438cc83bd84d65c5e4337e36f09cd'
sys.argv=[str(a.base),a.legacy]
txt=a.base.read_text();stop=txt.index('d=(1+np.sqrt(5))/2;vv=[]')
g={'__name__':'native_pinned_prefix','__file__':str(a.base)}
exec(compile(txt[:stop],str(a.base),'exec'),g)
S=np.r_[g['src'],g['src'][0]]; dirs=[1,1,1,0]; P=g['plus']; L,R=[],[]
J=np.unique(np.r_[g['I'], P[S[3],0]])
GAMMA=g['GAMMA'];idx=np.searchsorted(J,S)
mm=lambda a,b:np.einsum('...ij,...jk->...ik',a,b,optimize=False)
for k,(u,d) in enumerate(zip(S,dirs)):
 H=GAMMA[d]; ss,val=np.linalg.eigh(H); pp=[val[:,ss<0],val[:,ss>0]]
 for i,j in enumerate((u,int(P[u,d]))):
  col=np.zeros((12*len(J),6),complex);col[12*np.searchsorted(J,j):12*np.searchsorted(J,j)+12]=np.kron(pp[i],np.eye(3))
  L.append(col)
  rc=np.zeros_like(col); v= int(P[u,d]) if i==0 else u
  rc[12*np.searchsorted(J,v):12*np.searchsorted(J,v)+12]=np.kron(pp[i],np.eye(3));R.append(rc)
L=np.hstack(L);R=np.hstack(R)
ph=np.exp(1j*np.einsum('vi,pi->vp',g['x'][J],g['p'],optimize=False))
G=np.einsum('ip,jp,pab->ijab',ph,ph.conj(),g['sym'],optimize=True)/1296
G=np.einsum('ijab,cd->iacjbd',G,np.eye(3)).reshape(12*len(J),12*len(J))
B0=g['b0'][:,J].reshape(3,12*len(J),4);B3=g['b3'][:,J].transpose(0,3,1,2).reshape(3,4,12*len(J))
K=mm(mm(R.conj().T,G),L).reshape(8,6,48)
R0=np.stack([mm(mm(R.conj().T,G),b) for b in B0]).reshape(3,8,6,4)
L3=np.stack([mm(mm(b,G),L) for b in B3])
C0=np.array([[mm(mm(b,G),c) for c in B0] for b in B3])
from wilson_gauge import mul
adj=g['adjoint']
def obs(q,s,r,w):
 nw=len(q); h=adj(np.stack([q,s,r,np.broadcast_to(w,q.shape)],axis=1))-np.eye(3)
 d=np.empty((nw,8,6,6)); d[:,::2]=-np.kron(np.eye(2),h);d[:,1::2]=d[:,::2].swapaxes(-1,-2)
 M=np.einsum('wbik,bkj->wbij',d,K,optimize=False).reshape(nw,48,48)+np.eye(48)
 b=np.einsum('wa,abij->wbij',q[:,1:],R0)
 rhs=mm(d,b).reshape(nw,48,4)
 fac=[lu_factor(m,check_finite=False) for m in M]
 X=np.array([lu_solve(c,r,check_finite=False) for c,r in zip(fac,rhs)])
 LL=np.einsum('wa,aij->wij',r[:,1:],L3)
 G0=np.einsum('wa,wb,abij->wij',r[:,1:],q[:,1:],C0)
 mark=-np.trace(mm(GAMMA[0],G0-mm(LL,X)),axis1=-2,axis2=-1).real/216
 det=np.array([np.prod(np.diag(cm))*(-1)**np.count_nonzero(piv!=np.arange(48)) for cm,piv in fac])
 assert np.min(det.real)>0 and np.max(np.abs(det.imag))<1e-10
 pf=np.sqrt(det.real)
 e=np.exp(8*np.einsum('wi,wi->w',q,mul(w,s)) )
 # common exp(40(w0-1)) cancels in quotient; retain reported raw Wilson prefactor.
 return e*pf, e*pf*mark
def pol(u,t):
 x=np.linspace(0,pi,32001)
 cdf=np.r_[0,cumulative_trapezoid(np.sin(x)**2*np.exp(t*(np.cos(x)-1)),x)]
 angle=np.interp(u[:,0],cdf/cdf[-1],x)
 z=2*u[:,1]-1; phi=2*pi*u[:,2]; rr=np.sqrt(np.maximum(0,1-z*z))
 return np.array([np.cos(angle),np.sin(angle)*rr*np.cos(phi),np.sin(angle)*rr*np.sin(phi),np.sin(angle)*z]).T
# The action geometry residual pins orientation q·(w s), not an arbitrary rotated surrogate.
rg=np.random.default_rng(123)
def qz():
 w=rg.normal(size=4);return w/np.linalg.norm(w)
for _ in range(2):
 q,s,r,w=[qz() for j in range(4)]
 U=g['defect'].copy(); U[S[:3],1]=[q,s,r];U[S[3],0]=w
 _,W=g['curvature'](U,g['geo'])
 actual=(37-W+5)-3*q[0]-5*s[0]-4*r[0]-5*w[0]
 assert abs(actual-q@mul(w,s))<2e-12
a0=time.monotonic(); n=2**a.pow2
seq=qmc.Sobol(d=9,scramble=False).random_base2(a.pow2)
Q=pol(seq[:,:3],24);S0=pol(seq[:,3:6],40);R0s=pol(seq[:,6:9],32)
out=[]
if a.radial:
 f=(1+np.sqrt(5))/2
 dirs=np.array([np.roll([0,b,c*f],j) for j in range(3) for b in [-1,1] for c in [-1,1]])/np.sqrt(1+f*f)
 z,Z=g['tilted'](32,3)
 rs=np.array([np.r_[t,np.sqrt(1-t*t)*v] for t in z for v in dirs])
 weights=np.repeat(Z/12,12)
for th in ([0,pi/2,pi] if a.radial else [0,pi/6,pi/3,pi/2,2*pi/3,5*pi/6,pi]):
 w=np.array([np.cos(th),np.sin(th),0,0])
 if a.radial:
  y=np.concatenate([np.einsum('bmr,r->bm',np.array(obs(np.repeat(Q[j:j+4],36,axis=0),np.repeat(S0[j:j+4],36,axis=0),np.tile(rs,(min(4,n-j),1)),w)).reshape(2,-1,36),weights) for j in range(0,n,4)],axis=1)
 else:y=np.concatenate([np.array(obs(Q[j:j+128],S0[j:j+128],R0s[j:j+128],w)) for j in range(0,n,128)],axis=1)
 r=[y[1,:k].sum()/y[0,:k].sum() for k in [n//4,n//2,n]]
 out.append([float(th),list(map(float,r)),float(y[0].mean()),float(y[1].mean()),float(np.exp(40*(w[0]-1)))])
 print('theta',out[-1],time.monotonic()-a0,flush=True)
print(json.dumps(dict(status='NONCERTIFIED_FLOAT_DETERMINISTIC_EXPLORATION_NOT_SIGN',sample_type='deterministic Sobol from approximate inverse CDF',nodes=n,r_36_rule=a.radial,ratio_at_quarter_half_full=out,elapsed=time.monotonic()-a0)))
