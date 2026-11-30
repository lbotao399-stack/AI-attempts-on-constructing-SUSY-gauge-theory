"""Check the original two-spin determinants, their normalization, and both thermal images."""
from fractions import Fraction as F
from sympy import expand, symbols


def check_algebra():
    plus, minus, dplus, dminus, de, df = symbols('p q dp dq de df')
    tau1 = (dplus + dminus + de + df) / 2
    tau2 = (dplus - dminus + de - df) / 2
    s1, s2 = dplus+dminus-2*tau1, dplus-dminus-2*tau2
    assert expand(s2*tau1-s1*tau2-(dplus*df-dminus*de)) == 0
    assert expand((plus-minus)*tau2-(plus+minus)*tau1
                  +plus*(dminus+df)+minus*(dplus+de)) == 0


def thermal_atom(side, forward, backward, sigma, electric_only):
    # At energy M, the two temporal orientations interchange spin projections.
    def weight(s):
        return 2 - side*s if electric_only else 4
    return forward*weight(sigma) + backward*weight(-sigma)


def check_atom(side):
    # Exact check on an original 3-divisible period, keeping the reflected image.
    base = F(2593, 2592)
    n, t = 36, 12

    def row(gap, sigma, electric=False):
        return thermal_atom(side, base**(-gap), base**(gap-n), sigma, electric)

    def slope(sigma, electric=False):
        return (row(t+1, sigma, electric)-row(t-1, sigma, electric))/2

    p, q = row(t, 1), row(t, -1)
    tau1, tau2 = slope(1, True)+slope(-1, True), slope(1, True)-slope(-1, True)
    dc1, dc2 = slope(1)-slope(-1), slope(1)+slope(-1)
    num, den = dc1*tau1-dc2*tau2, (p-q)*tau2-(p+q)*tau1
    assert (1 if num > 0 else -1) == side and den > 0
    # The atom-only quotient includes both thermal images at finite N.
    assert num/den == side*(base-1/base)/4
    assert (base-1/base)/2 == F(5185, 13442112)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable all checks')
    check_algebra()
    for orientation in (1, -1):
        check_atom(orientation)
    print('Two symbolic determinant identities and both reflected threshold atoms passed.')
