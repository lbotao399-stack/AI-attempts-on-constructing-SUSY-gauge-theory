from pathlib import Path
from hashlib import sha256
import sys,json,numpy as np
for p,h in zip(sys.argv[1:],['fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e','888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d']):
 assert sha256(Path(p).read_bytes()).hexdigest()==h
assert len(sys.argv)==3
sys.path.insert(0,str(Path(sys.argv[1]).parent))
from wilson_gauge import adjoint
eps2=np.array([[0,1],[-1,0]],complex)
sig=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex)
e=2.**-30;c=(1-e*e)/(1+e*e);ell=2*e/(1+e*e)
R=adjoint(np.array([[c,ell,0,0],[c,0,ell,0],[1,0,0,0]]))
n=6
M0=None;Q={};Pfs=0.
def mul(x,y):return np.einsum('ij,jk->ik',x,y,optimize=False)
for p in np.ndindex(6,6,6):
 W=np.exp(2j*np.pi*np.asarray(p)/6)
 B=np.kron(np.eye(2),np.eye(3)-sum((R[k]*W[k]+R[k].T*W[k].conjugate())/8 for k in range(3)))
 P=sum(1j/2*np.kron(mul(eps2,sig[k]),R[k]*W[k]-R[k].T*W[k].conjugate()) for k in range(3))
 M=np.linalg.solve(B,.25*np.eye(6)); A=4*B+mul(P.conj().T,mul(M,P))
 QQ=np.linalg.solve(A,mul(P.conj().T,M));Q[p]=QQ
 Pfs+=float(np.sum(np.abs(P)**2))
 if p==(0,0,0):M0=np.linalg.solve(A,np.eye(6)[:,2])
assert M0 is not None
skew=max(float(np.max(np.abs(Q[p]+Q[tuple((-x)%6 for x in p)].T))) for p in Q)
assert skew<1e-12 and abs(Pfs-1944)<1e-9
qF=sum(float(np.sum(np.abs(a)**2)) for a in Q.values())
wedge=.5*qF-float(np.sum(np.abs(mul(Q[(0,0,0)],M0.conj()[:,None]))**2))/float(np.sum(np.abs(M0)**2))
assert wedge>0.0015
print(json.dumps(dict(status='PASS_NUMERIC_NATIVE_STATIC_LOCAL_SANITY',paired_skew_max_error=skew,static_native_P_frobenius_sq=Pfs,static_true_three_to_one_norm2_ratio=wedge,actual_global_normalized_Gram=False),indent=2))
