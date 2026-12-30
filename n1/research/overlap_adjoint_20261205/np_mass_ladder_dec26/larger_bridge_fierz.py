"""Actual 4^3×6 joint determinant bridge, mathematically flat starts and exact spectrum."""
import numpy as np,itertools,time,json,argparse
from scipy.linalg import eigh,solve
from threadpoolctl import threadpool_limits
import bridge as B,ladder as L,anomaly_readers as A
from joint_toron_run import gauge_block
from readers import rows
def flat_spectrum(shape,h):
 vals=[]
 for p in itertools.product(*[(2*np.arange(L)+1)*np.pi/L for L in shape]):
  for charge in [-2,0,2]:
   x=np.asarray(p)+charge*np.asarray(h)/np.asarray(shape)
   w=3-np.cos(x).sum();om=np.sqrt(w*w+np.sin(x)@np.sin(x))
   vals.extend([(1+w/om)/2]*4)
 return np.array(sorted(vals))
def flat_start(g,h,rng):
 U=np.array([np.cos(h[mu]/g.shape[mu])*B.I2+1j*np.sin(h[mu]/g.shape[mu])*B.S[2] for x,mu in g.lkeys]);V=np.array([B.I2.copy() for _ in g.pkeys]);Q=np.array([B.haar(rng) for _ in g.sites]);Qd=Q.conj().transpose(0,2,1)
 U=np.array([Q[g.idx[x]]@U[i]@Qd[g.idx[g.nb(x,mu)]] for i,(x,mu) in enumerate(g.lkeys)])
 V=np.array([Q[g.idx[x]]@V[i]@Qd[g.idx[x]] for i,(x,_,_) in enumerate(g.pkeys)])
 P=g.all_faces(U);logs=np.array([B.logplaquette(p,v,6.) for p,v in zip(P,V)]);assert np.all(np.isfinite(logs))
 assert np.max(abs(P-B.I2))<1e-12
 return U,V,P,logs
def dense_spectrum_projector(g,U):
 H=g.H(U).toarray(order='F')
 assert np.max(abs(H-H.conj().T))<1e-10
 e,W=eigh(H,overwrite_a=True,check_finite=False,driver='evd');del H
 assert min(abs(e))>1/np.sqrt(2)-1e-10
 positive=e>0;W=W[:,positive];P=W@W.conj().T;del W
 plus=g.ch>0;minus=~plus
 ap=eigh(P[np.ix_(plus,plus)],eigvals_only=True,overwrite_a=True,check_finite=False)
 am=1-eigh(P[np.ix_(minus,minus)],eigvals_only=True,overwrite_a=True,check_finite=False)
 vals=np.r_[ap,am];assert vals.min()>-1e-10 and vals.max()<1+1e-10
 return np.clip(vals,0,1),P,float(min(abs(e))),int(g.n//2-positive.sum())
def literal_center_from_projection(g,Proj,origins):
 D=g.ch[:,None]*Proj;D.flat[::g.n+1]+=(1-g.ch)/2
 R=np.zeros((g.n,12*len(origins)),complex);ci=np.kron(A.CI,np.eye(3))
 for i,y in enumerate(origins):R[12*g.idx[y]:12*g.idx[y]+12,12*i:12*i+12]=ci
 X=solve(D,R,assume_a='gen',check_finite=False);res=float(np.linalg.norm(D@X-R)/np.linalg.norm(R));Q=-X+R
 err=float(np.max(abs((g.ch[:,None]+np.tile(np.repeat([1.,1.,-1.,-1.],3),len(origins))[None,:])*Q)))
 return Q,res,err
def actual_readers(g,U,Proj):
 origins=((0,0,0,0),(1,1,1,1));offs=((1,1,0,0),(1,0,1,1),(0,1,1,2),(2,1,0,1),(1,1,1,3))
 Q,res,err=literal_center_from_projection(g,Proj,origins)
 def block(x,iy):return Q[12*g.idx[x]:12*g.idx[x]+12,12*iy:12*iy+12]
 out=[]
 for iy,y in enumerate(origins):
  _,ly,_,sy=A.reader_rows(g,U,y)
  for off in offs:
   x=tuple((p+q)%n for p,q,n in zip(y,off,g.shape));jx,_,kx,_=A.reader_rows(g,U,x);M=block(x,iy);J=(jx@M@ly.T).ravel();K=(kx@M@sy.T).ravel();der=[]
   for mu in range(4):
    xp=list(x);xm=list(x);xp[mu]=(xp[mu]+1)%g.shape[mu];xm[mu]=(xm[mu]-1)%g.shape[mu];xp=tuple(xp);xm=tuple(xm);assert x!=y and xp!=y and xm!=y
    der.append((A.B21(block(xp,iy))-A.B21(block(xm,iy)))/2)
   d=np.array([sum(A.T[mu,1,b]*der[mu] for mu in range(4)) for b in (2,3)])
   out.append(dict(y=y,x=x,offset=off,JLambda=A.fmt(J),oldKS=A.fmt(K),derivative=A.fmt(d),B21=A.fmt(A.B21(M))))
 return dict(D_residual=res,same_chiral_centered_error=err,profiles=out)
def main():
 p=argparse.ArgumentParser();p.add_argument('--seed',type=int,required=True);p.add_argument('--mass',type=float,default=.3);p.add_argument('--holonomy',required=True);p.add_argument('--steps',type=int,default=1600);p.add_argument('--angle',type=float,default=.25);p.add_argument('--toron-prob',type=float,default=.025);a=p.parse_args()
 g=B.Geometry((4,4,4,6));h=np.array([float(x) for x in a.holonomy.split(',')]);rng=np.random.default_rng(a.seed);t=time.monotonic()
 U,V,P,logs=flat_start(g,h,rng);ev=flat_spectrum(g.shape,h);assert ev.min()>1e-6
 print(json.dumps(dict(event='init',seed=a.seed,shape=g.shape,n=g.n,mass=a.mass,steps=a.steps,angle=a.angle,toron_prob=a.toron_prob,full_holonomy=h.tolist(),adjoint=L.adj(g,U),min_A=float(ev.min()),log_pf=[L.logpf(ev,m) for m in (.2,.3,.4,.8,0)],elapsed=time.monotonic()-t)),flush=True)
 np.savez_compressed('larger_'+str(a.seed)+'.npz',U=np.array([U]),Vaux=np.array([V]),Aev=np.array([ev]),seed=a.seed,mass=a.mass,shape=np.array(g.shape),beta=6.)
 u,v,p,ll,ac,tr,axisac,axistr=gauge_block(g,U,V,P,logs,rng,6.,a.steps,a.toron_prob,a.angle,'distributed')
 with threadpool_limits(limits=2):Aev,Proj,gap,index=dense_spectrum_projector(g,u)
 lr=L.logpf(Aev,a.mass)-L.logpf(ev,a.mass);lu=float(np.log(rng.uniform()));ok=bool(lu<lr)
 UU,VV,aa=(u,v,Aev) if ok else (U,V,ev)
 cap=float(max(np.linalg.norm(b-B.I2,2) for b in (p if ok else P)))
 print(json.dumps(dict(event='local',seed=a.seed,shape=g.shape,mass=a.mass,axis_accept=axisac,axis_trial=axistr,local_accept=ac,local_trial=tr,accepted=ok,logratio=float(lr),logu=lu,Hgap=gap,index=index,adjoint=L.adj(g,UU),min_A=float(aa.min()),max_plaquette_chord=cap,log_pf=[L.logpf(aa,m) for m in (.2,.3,.4,.8,0)],elapsed=time.monotonic()-t)),flush=True)
 np.savez_compressed('larger_'+str(a.seed)+'.npz',U=np.array([U,UU]),Vaux=np.array([V,VV]),Aev=np.array([ev,aa]),seed=a.seed,mass=a.mass,shape=np.array(g.shape),beta=6.,proposal_Aev=Aev,proposal_U=u,proposal_Vaux=v)
 if ok and aa.min()>1e-6:
  with threadpool_limits(limits=2):x=actual_readers(g,UU,Proj)
  print(json.dumps(dict(event='reader',seed=a.seed,mass=a.mass,logweight0=L.logpf(aa,0)-L.logpf(aa,a.mass),elapsed=time.monotonic()-t,**x)),flush=True)
 else:
  print(json.dumps(dict(event='reader_skip',seed=a.seed,why='rejected or near kernel')),flush=True)
if __name__=='__main__':
 from neutral_from_projection_fierz import actual_readers
 main()
