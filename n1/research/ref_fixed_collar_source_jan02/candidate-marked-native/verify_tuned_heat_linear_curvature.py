import numpy as np
from scipy.linalg import expm
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
 import verify_tuned_heat_smooth_gauge as base
N=base.N; I=base.I; g=base.g; G=base.G; sp=base.sp; loc=base.loc; rots=base.rots
for alpha in [0.005,0.01,0.02]:
 Ts=[]
 for mu in range(4):
  T=np.zeros_like(I)
  for x in sp:
   y=list(x); y[mu]=(y[mu]+1)%N; y=tuple(y)
   A=rots[mu%3]+(.3+.4*x[(mu+1)%4])*rots[(mu+1)%3]
   T[12*loc[x]:12*loc[x]+12,12*loc[y]:12*loc[y]+12]=(-1 if x[mu]==N-1 else 1)*np.kron(np.eye(4),expm(alpha*A))
  Ts.append(T)
 F=[I-T for T in Ts]; K=[X.conj().T@X/2 for X in F]
 delta=max(np.linalg.norm(x@y-y@x,2) for i,T in enumerate(Ts) for j,U in enumerate(Ts) if i!=j for x in (T,T.conj().T) for y in (U,U.conj().T))
 for i in range(4):
  for j in range(i+1,4):
   x,y=F[i],F[j]
   e1=x.conj().T@(x@y.conj().T-y.conj().T@x)@y
   e2=x.conj().T@y.conj().T@(x@y-y@x)
   assert np.linalg.norm(4*K[i]@K[j]-(y@x).conj().T@(y@x)-e1-e2)<1e-10
   assert np.linalg.norm(e1+e2,2)<=8*delta+1e-12
   assert np.linalg.eigvalsh(K[i]@K[j]+K[j]@K[i])[0]>=-4*delta-1e-12
 H=base.build(alpha); s,V=np.linalg.eigh(H)
 L=(V*(1/abs(s)))@V.conj().T
 assert np.linalg.eigvalsh(L)[-1]<=1+100*delta
 for x,k in zip(F,K):
  assert np.linalg.norm(k@L - x.conj().T@L@x/2-x.conj().T@(x@L-L@x)/2)<1e-10
 print('alpha',alpha,'delta',delta,'Re Wilson regulator deficit',1-min(s*s))
print('actual all-AP oriented difference linear defect identity PASS')
