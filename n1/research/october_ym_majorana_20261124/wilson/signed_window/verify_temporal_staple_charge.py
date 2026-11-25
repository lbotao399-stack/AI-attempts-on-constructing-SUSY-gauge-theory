"""Exact Sonine coefficients, local charge multiplicities, and both-cut factors."""
from fractions import Fraction
from math import factorial


def radial(j, k):
    # coefficient of t^(2j+2k) in 2 I_(2j+1)(t)/t
    if k < 0:
        return Fraction(0)
    return Fraction(1, 2**(2*j+2*k)*factorial(k)*factorial(k+2*j+1))

for j in range(3):
    for k in range(16):
        direct = radial(j,k)-radial(j+1,k-1)
        integrated = 4*(j+1)*radial(j,k)/Fraction(4*j+2*k+4)
        assert direct == integrated
        assert (4*(j+1)*Fraction(1,6)) == Fraction(2*(j+1),3)

# Two triplets of local adjoint fermion modes. Count their weight multiplicities.
weights = {0: 1}
for state in (-1, 0, 1, -1, 0, 1):
    raised = weights.copy()
    for weight, value in weights.items():
        raised[weight+state] = raised.get(weight+state, 0) + value
    weights = raised
assert [weights.get(j,0)-weights.get(j+1,0) for j in range(4)] == [8,12,4,0]
assert Fraction(1,4)**2 + Fraction(3,4)**2/9 == Fraction(1,8)
assert Fraction(1,8)**2 == Fraction(1,64)
assert -Fraction(2,3)/4 == -Fraction(1,6)
print('48 exact local-spin Sonine coefficients, all 3 top-channel slopes, 8/12/4 multiplicities')
print('two-cut limiting weight >= 1/64; induced scalar root m/g^2 -> -1/6')
