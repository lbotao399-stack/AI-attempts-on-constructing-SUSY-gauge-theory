import e07_homogeneous_control as A
from decimal import Decimal,localcontext
from scipy.linalg import qr
from itertools import product
import numpy as np
def op(tt,k):
 U=np.zeros((6,4,4)); U[:,:,0]=1
 U[:,1]=A.quat(1,A.F(1,200)); U[:,2]=A.quat(2,A.F(1,200))
 U[list(tt),1]=A.quat(1,-A.F(1,200))
 R=A.adjoint(U)
 D=np.eye(72,dtype=complex)*4; f=roots[list(k)]
 for t in range(6):
  I=slice(12*t,12*(t+1))
  for i in (1,2,3):
   D[I,I]-=f[i-1]*np.kron(A.PP[2*i],R[t,i])+f[i-1].conjugate()*np.kron(A.PP[2*i+1],R[t,i].T)
  q=(t+1)%6; J=slice(12*q,12*(q+1));sg=-1 if t==5 else 1
  D[I,J]-=sg*np.kron(A.PP[0],R[t,0]);D[J,I]-=sg*np.kron(A.PP[1],R[t,0].T)
 return D
s=np.sqrt(3)/2
roots=np.array([1, .5+1j*s,-.5+1j*s,-1,-.5-1j*s,.5-1j*s])
loops=[]; mQ=0; mR=0; ormax=0
for k in product(range(6),repeat=3):
 vals=[]
 for tt in ((2,), (1,3,4)):
  D=op(tt,k)
  Q,R=qr(D,check_finite=True)
  res=np.max(np.abs(np.einsum('ij,jk->ik',Q,R)-D))
  unit=np.max(np.abs(np.einsum('ji,jk->ik',Q.conj(),Q)-np.eye(72)))
  assert res<2e-13 and unit<2e-13
  assert np.max(np.abs(Q.real))<2 and np.max(np.abs(Q.imag))<2 and np.max(np.abs(R.real))<10 and np.max(np.abs(R.imag))<10
  assert np.max(np.abs(np.tril(R,-1)))==0
  with localcontext() as ctx:
   ctx.prec=70; val=Decimal(0)
   for z in np.diag(R):
    f=A.F(float(z.real))**2+A.F(float(z.imag))**2
    assert A.F(1,200)<f<100
    val+=(Decimal(f.numerator)/Decimal(f.denominator)).ln()/4
  vals.append(val)
 with localcontext() as ctx:
  ctx.prec=70; loops.append(vals[1]-vals[0])
print('ratio log',sum(loops),'minmax',min(loops),max(loops))
# Norm error from 72*(2e-13+dot bound + exact-input mismatch), verified in proof.
# gamma_576 < 1e-13, conservative complex l1 term mass ≤5760.
d=72*A.F(6,10**10)
g=A.F(1,6)
eta=d/g
ortho=72*A.F(2,10**10)
# Gaussian factor of 1/2, near-unitary defect coefficient 1/4.
err=432*(36*eta/(1-eta)+18*ortho/(1-ortho))+A.F(1,10**55)
assert err<A.F(1,200)

with localcontext() as ctx:
 ctx.prec=70
 z=sum(loops)
 lo=z-Decimal(err.numerator)/Decimal(err.denominator)
 hi=z+Decimal(err.numerator)/Decimal(err.denominator)
 assert Decimal('-.014')<lo<hi<Decimal('-.002')
print('physical m0 quiet base native Pf log ratio within',lo,hi)
from fractions import Fraction as F
s=2*F(1,200)/(1+F(1,200)**2)
w=-8*2*216*2*s*s
assert F('-.692')<w<F('-.691')
print('exact physical exterior Wilson log ratio',w,float(w))
