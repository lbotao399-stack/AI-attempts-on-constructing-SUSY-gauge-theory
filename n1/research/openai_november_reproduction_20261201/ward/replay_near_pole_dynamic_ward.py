"""Numerical replay of full actual zero-spatial AP symbols, not a Haar integral."""
from math import sqrt, log, cosh
import numpy as np

I2=np.eye(2,dtype=complex); O=np.zeros_like(I2)
sig=[np.array(x,complex) for x in ([[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]])]
g=[np.block([[O,I2],[I2,O]])]+[np.block([[O,1j*h],[-1j*h,O]]) for h in sig]
Gamma=g[0]; F=g[1]@g[2]; G=F@g[3]; I4=np.eye(4)
S=np.zeros((12,12),complex)
for i in range(3): S[4*i:4*i+4,4*i:4*i+4]=g[i+1]
J3=np.array([[0.,-1,0],[1,0,0],[0,0,0]])
Pperp=np.diag([1.,1.,0.])
I3=np.eye(3)
omega=.04
r=omega*sqrt(3)/2

for k in [18,22,26,29]:
  N=3*2**k; x=.01/(4*log(N)); m=-x
  assert abs(m)<1/2592 and omega/N<.001
  def coeff(a):
    a1,a2=1.5*a,.5*a
    d1,d2=sqrt(2*a1-a1*a1),sqrt(2*a2-a2*a2)
    return m+a2,m+a1,m+a1+a2,d1,d2
  def eq(a):
    m1,m2,m3,d1,d2=coeff(a)
    return m1*m2*m3+m1*d1*d1+m2*d2*d2
  lo,hi=.75*x,1.75*x
  for _ in range(70):
    a=(lo+hi)/2
    if eq(a)<0: lo=a
    else: hi=a
  m1,m2,m3,d1,d2=coeff((lo+hi)/2)
  L=1+d2*d2/m1**2+d1*d1/m2**2
  Bstar=d1*d1*d2*d2/(4*L)
  for q in [1.,8.]:
    d3=2*q/(sqrt(3)*N)
    a3=d3*d3/(1+sqrt(1-d3*d3))
    for rev in [1,-1]:
      d0=rev*omega/N
      a0=d0*d0/(1+sqrt(1-d0*d0))
      h=d0*m3/(d1*d2)
      M=np.diag([m1+a3,m2+a3,m3])
      K=np.array([[0,d3,d2],[d3,0,d1],[d2,d1,0]])
      Dsp=np.kron(M,I4)+np.kron(K,G)
      AB=np.hstack([f*G/2 for f in [d2*d3,d1*d3,d1*d2]])
      AT=np.hstack([d0*d2*F/2,d0*d1*F/2,np.zeros((4,4),complex)])
      AX=AB+Gamma@AT
      out=np.zeros(6,complex)
      for sgn in [1,-1]:
        for unit in np.exp(2j*np.pi*(np.arange(96)+.5)/96):
          dz=.3*unit/N; zz=sgn*q/N+dz
          v=zz*(2+zz)/(2*(1+zz)); w=-zz**2/(2*(1+zz))
          Dtw=np.kron(w*I3-v*d0*J3+(1-w)*a0*Pperp,I4)
          Dtw+=np.kron(v*I3+(1-w)*d0*J3-v*a0*Pperp,Gamma)
          Don=Dsp+S@Dtw@S
          c=AX@np.linalg.solve(Don,AX.conj().T)
          tau=AT@np.linalg.solve(Don,AX.conj().T)
          u=np.log1p(zz)
          wt=np.exp((N//3-1)*u)/(1+np.exp(N*u))*dz/96
          out+=wt*np.array([np.trace(c),np.trace(Gamma@c),N*v*np.trace(c),N*v*np.trace(Gamma@c),N*v*np.trace(tau)/h,N*v*np.trace(Gamma@tau)/h])
      c1,c2,dc1,dc2,t1,t2=(out/Bstar).real
      p=(t1*dc1-t2*dc2)*np.sign(h) # sign of true p, divided by B*² |h|/N²
      zz=lambda s,v:s*q-1j*v*r
      f=lambda z:z*np.exp(z/3)/(1+np.exp(z))
      lim=sum(1j*v*f(zz(s,v)) for s in [1,-1] for v in [1,-1]).real
      print(f'{N:>12} q={q:.0f} reversal={rev:+} c2={c2:+.6g} N Dc2={dc2:+.6g} N τ2/h={t2:+.6g} lim={rev*lim:+.6g} scaled p={p:+.6g}')
      assert c2>0 and dc2<0 and (p>0 if q==1 else p<0)
