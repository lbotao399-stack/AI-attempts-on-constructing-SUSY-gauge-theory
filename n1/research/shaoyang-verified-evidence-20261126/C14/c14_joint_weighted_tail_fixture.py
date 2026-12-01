"""Independent exact toy for combined C14 tail/pressure; not a gauge law."""
from fractions import Fraction as F

mu=(F(1,5),F(1,5),F(3,5))
s=(F(1,8),F(1,4),F(1))
# Uniformly scale every high weight: tilt probabilities are unchanged,
# but unnormalized cumulative mass follows the scale.
R=(F(1,5),F(2,5),F(1))
Zratio=F(3,2)

def check(factor):
    r=[factor*x for x in R]
    z=sum(p*x for p,x in zip(mu,r))
    nu=[p*x/z for p,x in zip(mu,r)]
    pressure=Zratio*z
    cumulative=pressure*(nu[0]+nu[1])
    exact=pressure*sum(p/v**2 for p,v in zip(nu,s) if v<=s[1])
    layer=cumulative/s[1]**2+pressure*nu[0]*(1/s[0]**2-1/s[1]**2)
    assert exact==layer
    return nu, cumulative, exact

a=check(F(1))
b=check(F(1,10))
assert a[0]==b[0]
assert a[1]==10*b[1] and a[2]==10*b[2]
print("PASS: identical tilted probability, tenfold combined pressure-tail difference, exact layer-cake")
