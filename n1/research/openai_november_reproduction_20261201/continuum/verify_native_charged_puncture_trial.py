"""Exact representation and normalized Haar checks for the charged trial."""
from fractions import Fraction as Q
from itertools import product

# Local color spin-one Casimir (real skew generators, hence minus sum R_a^2).
def eps(a, b, c):
    return ((a-b)*(b-c)*(c-a)) // 2 if len({a,b,c}) == 3 else 0

for i, j in product(range(3), repeat=2):
    assert -sum(eps(a,i,k)*eps(a,k,j)
                for a,k in product(range(3), repeat=2)) == 2*(i==j)

# Under normalized Haar, |U_11|^2 is uniform; the H_l subtraction
# is the mean under the squared reference harmonic z^l.
for l in range(32):
    mu = Q(l+1,l+2)
    norm2 = Q(1,l+1)
    assert Q(1,l+2) - mu*norm2 == 0
    hnorm2 = 4*(Q(1,l+3)-2*mu*Q(1,l+2)+mu**2*norm2)
    assert hnorm2/norm2 == Q(4*(l+1),(l+2)**2*(l+3))
    # Chebyshev recurrence for SU(2) characters, and exact shift
    # coefficient in the central projection of D chi_l.
    def chi(l, x):
        if l==0:
            return 1
        a,b=1,2*x
        for _ in range(1,l):
            a,b=b,2*x*b-a
        return b
    for x in [Q(-2,3),Q(-1,5),Q(0),Q(2,7),Q(1)]:
        rhs = chi(l+2,x) + (chi(l,x) if l>=1 else 0)
        rhs += chi(l-2,x) if l>=2 else 0
        assert chi(2,x)*chi(l,x) == rhs

print("9 Casimir, 64 normalized Haar moments, 160 character products passed")

for k1, k2 in [(Q(1),Q(1)),(Q(2,3),Q(1,5)),(Q(1,4),Q(1,7))]:
    for n in range(1,9):
        mult = (8,12,4)
        weights = [m*m*k**n for m,k in zip(mult,(1,k1,k2))]
        assert sum(weights) == 64 + 144*k1**n + 16*k2**n
        assert sum(j*(j+1)*w for j,w in enumerate(weights)) == 288*k1**n + 96*k2**n
print("24 exact native-kinetic projected one-link traces passed")
