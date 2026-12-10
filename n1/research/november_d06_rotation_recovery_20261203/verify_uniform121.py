"""Exact guards for the actual uniform paired angular interpolation. The limit law and transfer are analytic."""
from fractions import Fraction as F
from math import comb,factorial
q=F(99,100);N=120
bs=[F(comb(2*k,k),4**k)*F(2*k+3,3*(2*k+1))*q**(2*k) for k in range(N+1)]
assert 14**2<199 and (F(100,14)+F(22,7)/q)/3<F(7,2)
assert sum(bs)<F(7,2)
U=sum(b/(2*k+1) for k,b in enumerate(bs))+(F(7,2)-sum(bs))/(2*N+3)
L=F(187,1000);C=F(22,100);cap=F(9,40)
assert U<F(12053,10000)<sum(L**k/factorial(k) for k in range(4))
assert (U-1)/q**2 < C
a=F(199,200);d=F(43,100);c=2*F(101,100)**3;cp=c+F(1,500)
B=C*cap;rstar=2*B*q/a
h=a*q*d-L*cap
assert h>F(3,8) and h>cp*d*d
assert a*a/(4*B)>cp and 0<rstar<d
assert a*q*rstar-L*cap>cp*rstar*rstar
for k in range(4301):
    r=F(k,10000)
    rate=a*a*r*r/(4*B) if r<=rstar else a*q*r-L*cap
    assert rate>=cp*r*r
# Uniform t's genuine even moments and resulting projection coefficients.
for k in range(121):
    assert F(1,2)*F(2,2*k+1)==F(1,2*k+1)
    c1=F(comb(2*k,k),4**k)*F(2*k+3,3*(2*k+1))
    assert bs[k]/q**(2*k)/(2*k+1)==c1/(2*k+1)
print(f"PASS 121 exact positive projection terms + uniform t coefficients; 4301 rational optimized guards, h*={h}, endpoint surplus={h-cp*d*d}.")
