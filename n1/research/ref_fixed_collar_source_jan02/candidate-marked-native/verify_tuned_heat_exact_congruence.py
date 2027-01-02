import numpy as np
from scipy.linalg import expm
import contextlib,io
with contextlib.redirect_stdout(io.StringIO()):
 import verify_tuned_heat_smooth_gauge as base
# literal C and J source in actual gamma convention: realForm=γ? get direct exact paper matrices below
Jspin=np.array([[0,1,0,0],[-1,0,0,0],[0,0,0,1],[0,0,-1,0]],complex)
Gspin=np.diag([1,1,-1,-1]).astype(complex)
J=np.kron(np.eye(16),np.kron(Jspin,np.eye(3))); G=base.G
H=base.build(.015)
def transforms(H,J,G,T):
 C=G@J
 assert np.linalg.norm(H.T@J-J@H)<1e-10
 s,V=np.linalg.eigh(H)
 sg=(V*np.sign(s))@V.conj().T
 th=np.tanh(T*np.abs(s))
 t=(V*th)@V.conj().T
 B=(V*(th**(-.5)))@V.conj().T
 Q=np.sqrt(np.tanh(T))*B
 D=(np.eye(len(s))+G@sg)/2
 DT=(np.eye(len(s))+G@((V*np.tanh(T*s))@V.conj().T))/2
 A=C@(DT-(1-np.tanh(T))*np.eye(len(s))/2)
 Anew=C@D+J@(Q@G@Q-G)/2
 assert np.linalg.norm(A+A.T)<1e-10
 assert np.linalg.norm(Anew+Anew.T)<1e-10
 assert np.linalg.norm(B.T@A@B-Anew)<1e-10
 # use positive eigenvalues to avoid determinant overflow
 L=np.exp(-2*T*np.abs(s))
 assert abs(0.5*np.sum(np.log1p(L))+0.5*np.sum(np.log(th))-0.5*np.sum(np.log1p(-L)))<1e-11
 _,logB=np.linalg.slogdet(B)
 assert abs((-logB)-0.5*np.sum(np.log(th)))<1e-10
 return A,Anew,B
for T in [1,2,4]:
 transforms(H,J,G,T)
print('actual noncommuting literal AP path matrices, all scalar cancellation PASS')
# Independent 8-slot all ordered polynomial verification by literal exterior arithmetic.
def mul(f,g):
 out={}
 for a,c in f.items():
  for b,d in g.items():
   if a&b: continue
   inv=sum(((b&((1<<i)-1)).bit_count() for i in range(8) if (a>>i)&1))
   q=a|b;out[q]=out.get(q,0)+(-1)**inv*c*d
 return out
def expquad(A):
 F={(1<<i)|(1<<j):-A[i,j] for i in range(8) for j in range(i+1,8)}
 out={0:1.};term={0:1.}
 for k in range(1,5):
  term={i:v/k for i,v in mul(term,F).items()}
  for i,v in term.items():out[i]=out.get(i,0)+v
 return out
J2=np.kron(np.eye(2),Jspin); G2=np.kron(np.eye(2),Gspin)
rng=np.random.default_rng(841)
for j in range(3):
 H2=rng.normal(size=(8,8))+1j*rng.normal(size=(8,8))
 H2=(H2+H2.conj().T)/2
 H2=(H2-J2@H2.T@J2)/2
 A,An,B=transforms(H2,J2,G2,1.4+j/4)
 P,Q=expquad(A),expquad(An)
 fac=1/np.linalg.det(B)
 rows=[{1<<i:B[k,i] for i in range(8)} for k in range(8)]
 for mask in range(256):
  # Compare top coefficients for every canonical ordered raw source.
  raw=mul(P,{mask:1}).get(255,0)
  subst={0:1}
  for i in range(8):
   if mask>>i&1:subst=mul(subst,rows[i])
  got=fac*mul(Q,subst).get(255,0)
  assert abs(raw-got)<1e-10
print('768 independent canonical ordered exterior source masks and determinant PASS')
