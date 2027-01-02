"""Fixed tiny lattice exact operator identities and numerical noncommuting check.
Not a continuum convergence test or a physical gauge ensemble. """
import numpy as np
from itertools import product
from scipy.linalg import expm
N=2
sp=list(product(range(N),repeat=4)); loc={x:i for i,x in enumerate(sp)}
I=np.eye(192,dtype=complex)
g=np.array([
[[0,0,0,-1j],[0,0,-1j,0],[0,1j,0,0],[1j,0,0,0]],
[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],
[[0,0,-1j,0],[0,0,0,1j],[1j,0,0,0],[0,-1j,0,0]],
[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]] ],complex)
G=np.kron(np.eye(16),np.kron(np.diag([1,1,-1,-1]),np.eye(3)))
rots=np.array([[[0,0,0],[0,0,-1],[0,1,0]],[[0,0,1],[0,0,0],[-1,0,0]],[[0,-1,0],[1,0,0],[0,0,0]]],float)
def build(a):
 W=-I.copy()
 for mu in range(4):
  T=np.zeros_like(I)
  for x in sp:
   y=list(x); y[mu]=(y[mu]+1)%N; y=tuple(y)
   # non-flat, noncommuting real adjoint matrices, exact forward AP cut
   A=rots[mu%3]+(0.3+0.4*x[(mu+1)%4])*rots[(mu+1)%3]
   T[12*loc[x]:12*loc[x]+12,12*loc[y]:12*loc[y]+12]=(-1 if x[mu]==N-1 else 1)*np.kron(np.eye(4),expm(a*A))
  Gm=np.kron(np.eye(16),np.kron(g[mu],np.eye(3)))
  assert np.linalg.norm(T@T.conj().T-I)<1e-11
  W += I-(T+T.conj().T)/2+Gm@(T-T.conj().T)/2
 H=G@W
 assert np.linalg.norm(H-H.conj().T)<1e-11
 assert np.linalg.norm(H@H-W.conj().T@W)<1e-10
 return H
def calc(H,T):
 s,V=np.linalg.eigh(H); sign=(V*np.sign(s))@V.conj().T; ht=(V*np.tanh(T*s))@V.conj().T
 r=1-np.tanh(T)
 D=(I+G@sign)/2
 DT=(I+G@ht)/2
 R=G@((V*(np.sign(s)*(np.tanh(T*np.abs(s))-np.tanh(T))))@V.conj().T)/2
 E=DT-r*I/2-D
 assert np.linalg.norm(DT-r*I/2-((1-r)*D+R))<1e-11
 assert np.linalg.norm((D+D.conj().T)/2-D.conj().T@D)<1e-11
 return D,E
H0=build(0); H=build(0.015)
# exact flat eigenspectrum formula checked across dense real samples
for k in range(1,101):
 p=2*np.pi*np.array([(k*17)%101,(k*29)%101,(k*43)%101,(k*61)%101])/101
 v=np.sum(1-np.cos(p)); b=v-1; lam=np.sqrt(b*b+np.sum(np.sin(p)**2))
 assert lam>=1-1e-14
 if b<0:
  assert 0<=lam-1<=0.5*(1+b/lam)**2+1e-14
for T in (1,2,4):
 D0,E0=calc(H0,T); D,E=calc(H,T)
 eT=1-np.tanh(T)+2*T*np.exp(-2*T)
 ev=np.linalg.eigvalsh((E0+E0.conj().T)/2+eT*(D0+D0.conj().T)/2)[0]
 assert ev>=-1e-12
 # transfer actual measured norm differences, check claimed inequality.
 eps=eT*np.linalg.norm(D-D0,2)+np.linalg.norm(E-E0,2)
 lo=np.linalg.eigvalsh((D+E+(D+E).conj().T)/2)[0]
 assert lo>=-eps-1e-12
 print(T, 'flat quadratic lower',ev,'nonflat lower',lo,'actual transfer expense',eps)
print('noncommuting literal all-AP fixed-size identities PASS')
