"""Exact arithmetic tests of thresholds and fixed-charge phase receiver."""
from fractions import Fraction as F
import random
rng=random.Random(77377)
tau=F(15,16)
# Energies normalized by pi^2. Charge in units of adjoint four.
assert tau*3*F(9,5)==F(81,16)
assert tau*3*F(9,5)*(1-F(68,81)/4)==4
assert tau*3*(F(9,5)-F(17,45))==4
assert 3*F(9,5)*(1-F(28,27)/4)==4
assert F(149,200)*3*F(9,5)>4
assert F(149,200)*F(4,3)<1

# Direct cumulant identity for positive exact finite polynomials in exp(i theta Q).
for _ in range(1000):
    q=list(range(-6,7))
    w=[F(rng.randrange(1,1000),rng.randrange(1,1000)) for x in q]
    wa=[v*F(rng.randrange(1,1000),rng.randrange(1,1000)) for v in w]
    def moments(c):
        Z=sum(c)
        return sum(v*x for v,x in zip(c,q))/Z, sum(v*x*x for v,x in zip(c,q))/Z
    mu,s=moments(w);mua,sa=moments(wa)
    # At zero use real moment-generating parameter h = i theta.
    # (log Z_a/Z)'=mu_a-mu, "(log ratio)"''=variance_a-variance.
    Z=sum(w);Za=sum(wa)
    v1=sum(v*x for v,x in zip(w,q));v2=sum(v*x*x for v,x in zip(w,q))
    a1=sum(v*x for v,x in zip(wa,q));a2=sum(v*x*x for v,x in zip(wa,q))
    R0=Za/Z;R1=a1/Z-Za*v1/Z**2
    R2=a2/Z-2*a1*v1/Z**2-Za*v2/Z**2+2*Za*v1*v1/Z**3
    assert R1/R0==mua-mu
    assert R2/R0-(R1/R0)**2==(sa-mua*mua)-(s-mu*mu)
print("PASS exact action exponents and 1,000 finite positive polynomial cumulant identities.")
print("Actual complex strip pressure, physical profile charge grading and comparator coverage are mathematical hypotheses, not tested by this script.")
