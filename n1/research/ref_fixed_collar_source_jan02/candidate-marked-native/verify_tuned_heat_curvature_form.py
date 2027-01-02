import numpy as np
from scipy.linalg import expm
from itertools import product
# reuse original literal gamma source setup; suppress prior output only for duplicate call
import contextlib,io
with contextlib.redirect_stdout(io.StringIO()):
 import verify_tuned_heat_smooth_gauge as base
N=base.N; I=base.I; g=base.g; G=base.G; sp=base.sp; loc=base.loc; rots=base.rots
for alpha in [0.01,0.02,0.05]:
 Ts=[]
 for mu in range(4):
  T=np.zeros_like(I)
  for x in sp:
   y=list(x); y[mu]=(y[mu]+1)%N; y=tuple(y)
   A=rots[mu%3]+(.3+.4*x[(mu+1)%4])*rots[(mu+1)%3]
   T[12*loc[x]:12*loc[x]+12,12*loc[y]:12*loc[y]+12]=(-1 if x[mu]==N-1 else 1)*np.kron(np.eye(4),expm(alpha*A))
  Ts.append(T)
 K=[I-(T+T.conj().T)/2 for T in Ts]; S=[(T-T.conj().T)/(2j) for T in Ts]
 gamma=[np.kron(np.eye(16),np.kron(z,np.eye(3))) for z in g]
 ka=sum(K); A=1j*sum(x@y for x,y in zip(gamma,S)); H=G@(-I+ka+A)
 X=H@H-I; E=ka@A-A@ka+sum(gamma[i]@gamma[j]@(S[i]@S[j]-S[j]@S[i]) for i in range(4) for j in range(i+1,4))
 assert np.linalg.norm(X-ka@ka+sum(x@x for x in K)-E)<1e-10
 delta=max(np.linalg.norm(x@y-y@x,2) for i,T in enumerate(Ts) for j,U in enumerate(Ts) if i!=j for x in (T,T.conj().T) for y in (U,U.conj().T))
 assert np.linalg.norm(E,2)<=100*delta
 for t in [1,2,4]:
  D,err=base.calc(H,t); R=err+(1-np.tanh(t))*D
  # exact form receiver: check actual normalized |Re R| on K+sqrt(delta).
  Q=ka+np.sqrt(delta)*I
  e,V=np.linalg.eigh(Q); qi=(V*e**-.5)@V.conj().T
  q=np.linalg.norm(qi@((R+R.conj().T)/2)@qi,2)
  assert q<100*np.exp(-t/2)
 print('alpha',alpha,'actual max oriented commutator delta',delta,'E/delta',np.linalg.norm(E,2)/delta)
print('actual Wilson commutator expansion and curvature form diagnostic PASS')
