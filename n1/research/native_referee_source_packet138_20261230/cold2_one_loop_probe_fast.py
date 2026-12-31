import numpy as np, itertools as it, time, sys
import cold2_one_loop_probe as base
# Vectorized sparse assembly, same exact local coefficients.
a_rec=[];v_rec=[]
for n,pl in enumerate(base.plaq):
 for k,j,o,s in pl:
  (a_rec if k=='a' else v_rec).append((n,j,*o,s))
def arr(x):
 x=np.array(x);return x[:,0],x[:,1],x[:,2:6],x[:,6]
ar,ac,ao,asgn=arr(a_rec);vr,vc,vo,vsgn=arr(v_rec)
def DE(p):
 A=np.zeros((96,45),complex);E=np.zeros((96,4),complex)
 np.add.at(A,(ar,ac),asgn*np.exp(1j*(ao@p)))
 np.add.at(E,(vr,vc),vsgn*np.exp(1j*(vo@p)))
 return A,E
base.DE=DE
def inv(k):
 A,_=DE(k);return np.linalg.inv(A.conj().T@A)
def qone(pval,N):
 p=np.array([pval,0,0,0]);a,tq,rec=base.local(p)
 er=np.array([r[0] for r in rec]);fr=np.array([r[1] for r in rec])
 oe=np.array([r[2] for r in rec]);of=np.array([r[3] for r in rec])
 h=np.array([r[4] for r in rec]);m=np.array([r[5] for r in rec])*np.exp(-1j*(oe@p))
 w=np.array([r[6]+2*r[7] for r in rec])
 off=of-oe
 val=0.
 for k0 in it.product(range(N),repeat=4):
  k=2*np.pi*np.array(k0)/N
  phase=np.exp(1j*(off@k));M=np.zeros((45,45),complex);W=M.copy()
  np.add.at(M,(er,fr),phase*m);np.add.at(W,(er,fr),phase*w)
  C=inv(k);Cp=inv(k+p)
  val+=0.5*np.trace(C@W-2*Cp@M@C@M.conj().T).real
 return val/N**4+2/3*np.vdot(a,a).real,tq
N=int(sys.argv[1]);q0=None
for p in map(float,sys.argv[2:]):
 t=time.time();q,tq=qone(p,N)
 if q0 is None:q0=q
 print('N,p,q1,treeq,seconds',N,p,q,tq,time.time()-t,flush=True)
 if p!=0:print('kappa raw, subtract-q0',q/(4*np.sin(p/2)**2),(q-q0)/(4*np.sin(p/2)**2),flush=True)
