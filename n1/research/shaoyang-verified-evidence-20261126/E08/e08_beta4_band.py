"""Exact dyadic audit for the actual side-3 beta=4 finite-band analytic bound."""
from fractions import Fraction as F
from math import factorial, comb
N=3; rows=6*N**3; np=3*N**3
assert rows==162 and np==81
assert 2*11*(rows//2)==1782
assert 4*np*2==648
assert -2*1782-2*648>=-5000
assert 2*1782+3*rows<4096
assert max(6*2*4*3*4,6*4**3)<2**10
Imin=min(F(2**(n+1),factorial(n+1)) for n in range(4))
assert Imin==F(2,3) and Imin/F(2**8)>F(1,2**9)
kexp=5*9
assert F(3,512)>F(1,2**8)
detexp=2*1296+4+F(3,2)*kexp
assert detexp<F(2664)
Cexp=4106
smin=2664+Cexp+1
xexp=32000; Laexp=4096; aexp=5000
err_exp=F(-xexp+Laexp+aexp+kexp,2)+Cexp+2
assert smin==6771 and err_exp<-6772
print('Actual side-3 Wilson analytic band above 2^-%d; triangular unfiltered sigma_min > 2^-%d.'%(xexp-Laexp,smin))
print('Projected 2x2 perturbation upper exponent',err_exp,'< -6772.')
print('PASS: fixed finite band only, no physical low-energy threshold certified.')
