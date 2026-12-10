#!/usr/bin/env python3
"""Exact complex half-clock pairs and local relative commutator subtraction."""
import sympy as S
from fractions import Fraction
from random import Random
rng=Random(117099)
qs=[S.Rational(n,d)**2 for d in range(2,9) for n in range(1,d)]
nsym=ncancel=nnyq=0
for N in (4,8,12):
 for q in qs:
  rt=S.sqrt(q)
  for k in (N//4,N//2,3*N//4):
   u=S.pi*S.Rational(2*k,N)
   c=S.cos(u/2);sn=S.sin(u/2); z=2-2*S.cos(u);den=(1-q)**2+q*z
   R=(rt+1/rt)/2
   h=S.Rational(rng.randint(-5,5),5); b=S.Rational(rng.randint(-5,5),6)
   s=h+S.I*b
   phase=(c-S.I*sn)
   dft=S.expand(phase*sum(S.expand((S.cos(u*t)-S.I*S.sin(u*t))*(s*q**t*rt+S.conjugate(s)*q**(N-t-1)*rt)) for t in range(N)))
   exact=2*rt*(1-q**N)*((1-q)*c*h+(1+q)*sn*b)/den
   assert S.simplify(dft-exact)==0
   nym=4*q*sn/den; ref=4*sn/z
   assert S.simplify(nym-ref+4*sn*(1-q)**2/(z*den))==0
   new=(1-q**N)*(4*q*(1-q)*c/(1+q)/den*(R*h)+nym*R*b)
   assert S.simplify(new-exact)==0
   weight=(1-q)*(1-q**(N-1))
   assert abs((1-q**N)*4*q*(1-q)*c/(1+q)/den) <= 100*weight
   assert abs((1-q**N)*(nym-ref)) <= 100*weight
   nsym+=1;ncancel+=1
   if k==N//2 and b != 0:
    assert exact != 0
    nnyq+=1
# Thermal commutator weighted pair equality in actual matched basis form.
ntrace=0
for N in (2,4,6,8):
 for it in range(12):
  ds=[S.Rational(3),S.Rational(2),S.Rational(1)]
  lam=[x*x for x in ds];Z=sum(x**N for x in lam)
  H=S.zeros(3);G=S.zeros(3)
  for i in range(3):
   H[i,i]=rng.randint(-3,3);G[i,i]=rng.randint(-3,3)
   for j in range(i+1,3):
    H[i,j]=rng.randint(-3,3)+S.I*rng.randint(-2,2);H[j,i]=S.conjugate(H[i,j])
    G[i,j]=rng.randint(-3,3)+S.I*rng.randint(-2,2);G[j,i]=S.conjugate(G[i,j])
  A=S.Matrix(3,3,lambda i,j:ds[j]/ds[i]*G[i,j])
  R=(A+A.conjugate().T)/2
  assert R==R.conjugate().T
  tr=S.trace(S.diag(*[x**N/Z for x in lam])*(H*R-R*H))/(2*S.I)
  paired=sum((lam[i]**N-lam[j]**N)/Z*S.im(H[i,j]*R[j,i]) for i in range(3) for j in range(i+1,3))
  assert S.simplify(tr-paired)==0
  def D(M):
   return S.trace(S.diag(*[x**N/Z for x in lam])*M*M)-S.trace(S.diag(*[x**(N-1)/Z for x in lam])*M*S.diag(*lam)*M)
  for M in (H,R):
   Dp=sum((lam[i]**N-lam[i]**(N-1)*lam[j]-lam[j]**(N-1)*lam[i]+lam[j]**N)/Z*(S.re(M[i,j])**2+S.im(M[i,j])**2) for i in range(3) for j in range(i+1,3))
   assert S.simplify(D(M)-Dp)==0 and Dp>=0
  ntrace+=1
print(f"PASS {nsym} complex half-clock paired DFTs, {ncancel} exact local relative cancellation and hard budgets, {nnyq} nonzero Nyquist imaginary controls, {ntrace} relative commutator and first-difference thermal sums")
