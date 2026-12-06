"""Exact finite Haar and normalized-remainder checks for the D06 certificate."""

from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod


def sphere_moment(powers):
    """Normalized Haar on the unit three-sphere in four coordinates."""
    if any(power % 2 for power in powers):
        return Q(0)
    numerator = prod(prod(range(1, power, 2)) for power in powers)
    denominator = prod(range(4, 4 + sum(powers), 2))
    return Q(numerator, denominator)


def quaternion_basis_product(left, right):
    """Return the signed product of two elements of (1, i, j, k)."""
    if left == 0:
        return 1, right
    if right == 0:
        return 1, left
    if left == right:
        return -1, 0
    cyclic = (left, right) in ((1, 2), (2, 3), (3, 1))
    return 1 if cyclic else -1, 6 - left - right


def plaquette_terms():
    """Scalar part of U0 U1 U2* U3* on four independent SU(2) links."""
    terms = []
    for indices in product(range(4), repeat=4):
        sign, basis = 1, 0
        for link, coordinate in enumerate(indices):
            local, basis = quaternion_basis_product(basis, coordinate)
            sign *= local
            if link >= 2 and coordinate != 0:
                sign = -sign
        if basis == 0:
            terms.append((indices, sign))
    return terms


def four_link_moment(terms):
    """Each term chooses one component per link, with a signed coefficient."""
    coeff = prod(term[1] for term in terms)
    for link in range(4):
        labels = [term[0][link] for term in terms]
        coeff *= sphere_moment([labels.count(j) for j in range(4)])
        if coeff == 0:
            break
    return coeff


def plaquette_checks():
    terms = plaquette_terms()
    assert len(terms) == 64
    assert sum(four_link_moment((a,)) for a in terms) == 0
    square = sum(four_link_moment((a, b)) for a in terms for b in terms)
    assert square == Q(1, 4)
    assert sphere_moment((2, 2, 0, 0)) == Q(1, 24)
    assert sphere_moment((4, 0, 0, 0)) == Q(1, 8)
    print("four SU(2) links: 64 plaquette terms, Haar(t) = 0, Haar(t^2) = 1/4")


def approximate_integral(coeffs, order):
    """Integral of P(t) times the Taylor polynomial for exp(-(1-t))."""
    value = Q(0)
    for k in range(order + 1):
        for j in range(k + 1):
            multiplier = Q((-1) ** (k + j) * comb(k, j), factorial(k))
            value += multiplier * sum(
                coeff * sphere_moment((j + power, 0, 0, 0))
                for power, coeff in enumerate(coeffs)
            )
    error = Q(2 ** (order + 1), factorial(order + 1)) * sum(map(abs, coeffs))
    return value, error


def ratio_bounds(numerator_coeffs, denominator_coeffs, order):
    n, en = approximate_integral(numerator_coeffs, order)
    d, ed = approximate_integral(denominator_coeffs, order)
    if abs(d) <= ed:
        return None
    return max(Q(0), abs(n) - en) / (abs(d) + ed), (abs(n) + en) / (abs(d) - ed)


def signed_ratio_check():
    delta = Q(1, 16)
    d = (1 + delta, -3, -1)
    assert sum(d) < 0 < sum(v * (-1) ** j for j, v in enumerate(d))
    assert ratio_bounds((1,), d, 2) is None
    lower, upper = ratio_bounds((1,), d, 18)
    assert lower < 16 < upper
    assert upper - lower < Q(1, 1_000_000)
    print("signed single-plaquette control: order 2 unresolved, order 18 encloses 16")
    print("enclosure width < 1/1000000; all arithmetic rational")


if __name__ == "__main__":
    plaquette_checks()
    signed_ratio_check()
