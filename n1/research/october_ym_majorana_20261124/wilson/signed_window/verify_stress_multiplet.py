"""Exact Euclidean Clifford projections and separated spin-two Wick contractions."""
from fractions import Fraction
from functools import cache
from itertools import combinations, product

axes = range(4)
planes = list(combinations(axes, 2))
pairs = list(product(axes, repeat=2))


def delta(i, j):
    return int(i == j)


@cache
def trace(*word):
    # Normalized trace in the four-component Euclidean spin representation.
    if any(word.count(i) % 2 for i in axes):
        return 0
    return (-1) ** sum(x > y for j, x in enumerate(word) for y in word[j + 1:])


def plane_component(p, i, j):
    return delta(p, (i, j)) - delta(p, (j, i))


def gauge_tensor(mu, nu, p, q):
    return (sum(plane_component(p, mu, j) * plane_component(q, nu, j) for j in axes)
            - Fraction(1, 2) * delta(mu, nu) * delta(p, q))


def gauge_projection(mu, nu, p, q):
    return trace(nu, *p, mu, *q)


def check_current_variation():
    for mu, nu in pairs:
        for p, q in product(planes, repeat=2):
            assert (gauge_projection(mu, nu, p, q) + gauge_projection(mu, nu, q, p)
                    == 2 * (gauge_tensor(mu, nu, p, q) + gauge_tensor(mu, nu, q, p)))
    # The coefficient of each derivative on the Majorana equals the stated
    # kinetic bilinear modulo a right factor of the Dirac operator. Test the
    # identity against all 16 Clifford basis elements, which span the matrices.
    basis = [indices for n in range(5) for indices in combinations(axes, n)]
    for mu, nu, j in product(axes, repeat=3):
        for word in basis:
            lhs = sum(trace(*word, mu, i, j, nu, i) for i in axes if i != j)
            rhs = 4 * delta(j, nu) * trace(*word, mu) - trace(*word, mu, nu, j)
            assert lhs == rhs


def time_reflection(i):
    return 1 - 2 * delta(i, 0)


def gauge_covariance(mu, nu, k, l):
    # At unit time and with the two powers of pi^2 removed, the curvature
    # covariance on positive planes is diagonal with these reflection signs.
    result = 0
    for p, q in product(planes, repeat=2):
        sign = time_reflection(p[0]) * time_reflection(p[1])
        sign *= time_reflection(q[0]) * time_reflection(q[1])
        result += (sign * gauge_tensor(mu, nu, p, q)
                   * (gauge_tensor(k, l, p, q) + gauge_tensor(k, l, q, p)))
    return result


@cache
def spinor_coeff(axis, direction, derivatives):
    # Coefficient of gamma_axis in the Dirac kernel and its first two
    # derivatives at direction * e_0, with pi^2 removed.
    if not derivatives:
        return Fraction(direction * delta(axis, 0), 2)
    if len(derivatives) == 1:
        j, = derivatives
        return Fraction(delta(axis, j), 2) - 2 * delta(j, 0) * delta(axis, 0)
    j, k = derivatives
    return direction * (-2 * (delta(axis, j) * delta(k, 0) + delta(axis, k) * delta(j, 0)
                              + delta(j, k) * delta(axis, 0))
                        + 12 * delta(j, 0) * delta(k, 0) * delta(axis, 0))


@cache
def fermion_loop(i, j, k, l):
    # Trace on the closed loop gives four times the normalized trace.
    # Both bidirectional derivatives act as d/du + d/dv on the two lines.
    result = 0
    for a, b in pairs:
        spin = 4 * trace(i, a, k, b)
        for left, right in (((j, l), ()), ((j,), (l,)), ((l,), (j,)), ((), (j, l))):
            result += spin * spinor_coeff(a, 1, left) * spinor_coeff(b, -1, right)
    return -result


def check_stress_covariance():
    for mu, nu, k, l in product(axes, repeat=4):
        target = ((delta(mu, k) * delta(nu, l) + delta(mu, l) * delta(nu, k))
                  * Fraction(time_reflection(mu) * time_reflection(nu), 2)
                  - Fraction(delta(mu, nu) * delta(k, l), 4))
        assert gauge_covariance(mu, nu, k, l) == 4 * target
        loops = sum(fermion_loop(i, j, s, t) for i, j in ((mu, nu), (nu, mu))
                    for s, t in ((k, l), (l, k)))
        assert Fraction(2, 8**2) * loops == target


if __name__ == "__main__":
    check_current_variation()
    check_stress_covariance()
    print("Exact supercurrent projections and 256 stress covariance entries passed.")
    print("Three adjoint colors, shear coefficients times pi^4: Maxwell 6, Majorana 3/2, total 15/2.")
