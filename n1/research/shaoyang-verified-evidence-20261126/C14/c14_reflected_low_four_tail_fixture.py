"""Exact inverse-square tail controls; no Wilson law claimed."""
from fractions import Fraction as F

a = F(1, 4)
# Density 4 s^3 gives CDF a^4 and inverse-square expectation 2a^2.
assert (a**4/a**2 + 2*a**2/2) == 2*a**2
# Two included atoms, one at the threshold; the third is excluded.
s = [F(1, 8), F(1, 4), F(1, 2)]
mu = [F(1, 5), F(1, 5), F(3, 5)]
hi = [F(1, 50), F(1,10), F(1)]
mass = sum(p*r for p,r in zip(mu,hi))
nu = [p*r/mass for p,r in zip(mu,hi)]
assert sum(nu) == 1
direct = sum(p/v**2 for p,v in zip(nu,s) if v <= a)
tail_integral = (nu[0]+nu[1])/a**2 + nu[0]*(1/s[0]**2-1/a**2)
assert direct == tail_integral
unweighted = sum(p/v**2 for p,v in zip(mu,s) if v<=a)
original_weighted = sum(p*r/v**2 for p,r,v in zip(mu,hi,s) if v<=a)
assert mass*direct == original_weighted == F(72,125)
assert unweighted == 16 and unweighted > 25*original_weighted
print("PASS p=4 saturation, exact end-point atom integral, and correlated high-weight control")
