"""Independent AP momentum-space literal centered propagator benchmark."""
import numpy as np,itertools
from scipy.linalg import eigh,solve
from threadpoolctl import threadpool_limits
import anomaly_readers as A
import bridge as B
g=B.Geometry((2,2,2,2));U=np.array([B.I2 for _ in g.lkeys]);H=g.H(U).toarray()
with threadpool_limits(limits=2):
 e,Q=eigh(H,check_finite=False);S=(Q*np.sign(e))@Q.conj().T;D=(np.eye(g.n)+g.ch[:,None]*S)/2;ci=np.kron(np.eye(len(g.sites)),np.kron(A.CI,np.eye(3)));P=-solve(D,ci)+ci
out=[];mom=[(2*np.arange(L)+1)*np.pi/L for L in g.shape]
for x in g.sites:
 for y in g.sites:
  C=np.zeros((4,4),complex)
  for p in itertools.product(*mom):
   sp=np.sin(p);w=3-sum(np.cos(p));om=np.sqrt(w*w+sp@sp);C+=np.exp(1j*np.dot(p,np.array(x)-y))*1j*np.einsum('a,aij->ij',sp,B.G)@A.CI/(om+w)/len(g.sites)
  b=P[12*g.idx[x]:12*g.idx[x]+12,12*g.idx[y]:12*g.idx[y]+12];out.append(np.max(abs(b-np.kron(C,np.eye(3)))))
assert max(out)<1e-12
assert np.max(abs(P+P.T))<1e-12
assert np.max(abs((g.ch[:,None]+g.ch[None,:])*P))<1e-12
print('PASS all 256 site-pair AP Fourier blocks, maximum literal center difference',max(out))
