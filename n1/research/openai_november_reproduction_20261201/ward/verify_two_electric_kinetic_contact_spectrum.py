from fractions import Fraction as F
from math import factorial

# Modified Bessel coefficients, without the common e^-beta factor:
# I_n(beta)=sum_{k >= 0} (beta/2)^(n+2k)/(k!(n+k)!).
# Compare coefficients of the exact central Haar differentiation
# for Kq and Kw^2. Integration by parts predicts, respectively,
# (I'_{l+1}- I_{l+1}/beta)/beta and
# -(l(l+2)/beta^2) I_{l+1}/beta + 3/ beta times the first.
def ik(n,k):
    return F(1,2**(n+2*k)*factorial(k)*factorial(n+k))
ct=0
for l in range(24):
 n=l+1
 for k in range(18):
    p=n+2*k
    q=(p-1)*ik(n,k)
    q_rhs=l*ik(n,k)+(ik(n+1,k-1) if k else 0)
    assert q==q_rhs
    r=-l*(l+2)*ik(n,k)+3*q
    r_rhs=-l*(l-1)*ik(n,k)+(3*ik(n+1,k-1) if k else 0)
    assert r==r_rhs
    ct+=2

def bessel_interval(n,b,K=100):
    first=(b/2)**n/factorial(n)
    t=lo=first
    for k in range(1,K+1):
        t*= (b/2)**2/(k*(n+k))
        lo+=t
    ratio=(b/2)**2/((K+1)*(n+K+1))
    assert 0<ratio<1
    return lo,lo+t*ratio/(1-ratio)
sign=0
for b in (F(4),F(9),F(16),F(25),F(36)):
  for l in range(40):
    l1,h1=bessel_interval(l+1,b)
    l2,h2=bessel_interval(l+2,b)
    ratio_lo, ratio_hi = l2/h1,h2/l1
    assert 0<ratio_lo<=ratio_hi<1
    assert l/b+ratio_lo>0
    if l in (0,1):
        assert -l*(l-1)/b**2+3*ratio_lo/b>0
        sign+=1
    if l*(l-1)>=3*b:
        assert -l*(l-1)/b**2+3*ratio_hi/b<0
        sign+=1
print(f"{ct} exact Bessel coefficient recurrences; {sign} enclosed contact signs")
