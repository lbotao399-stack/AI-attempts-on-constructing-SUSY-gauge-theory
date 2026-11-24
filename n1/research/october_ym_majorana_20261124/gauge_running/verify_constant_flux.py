"""Integer Abelian transport replay on periodic tori and the exact flux annihilator."""

from fractions import Fraction as F
from itertools import product
from math import factorial

import sympy as sp


def translated(point, direction, delta, period):
    coords = list(point)
    coords[direction] = (coords[direction] + delta) % period
    return tuple(coords)


def evaluate_path(link, point, steps, period):
    phase = 0
    for direction, sign in steps:
        if sign < 0:
            point = translated(point, direction, -1, period)
        phase += sign * link(point, direction)
        if sign > 0:
            point = translated(point, direction, 1, period)
    return phase, point


def check_torus(coarse_period, n):
    period = 3 * coarse_period
    modulus = period**2

    def link(point, direction):
        if direction == 0:
            return -n * point[1]
        if direction == 1 and point[1] == period - 1:
            return n * period * point[0]
        return 0

    def offset_flux(offset, direction):
        if direction == 0:
            return -3 * n * offset[1]
        if direction == 1:
            return 3 * n * offset[0]
        return 0

    def polar(point, direction):
        root = tuple(3 * k for k in point)
        triple = [(direction, 1)] * 3
        return evaluate_path(link, root, triple, period)[0] + offset_flux((1, 1, 1, 1), direction)

    comparisons = 0
    for a, b in product((0, coarse_period - 1), repeat=2):
        coarse_root = (a, b, 0, 0)
        root = tuple(3 * k for k in coarse_root)
        for direction in range(4):
            triple = [(direction, 1)] * 3
            thin, end = evaluate_path(link, root, triple, period)
            for offset in product(range(3), repeat=4):
                connector = [(i, 1) for i, count in enumerate(offset) for _ in range(count)]
                reverse = [(i, -1) for i, _ in reversed(connector)]
                phase, actual_end = evaluate_path(link, root, connector + triple + reverse, period)
                assert actual_end == end
                assert (phase - thin - offset_flux(offset, direction)) % modulus == 0
                comparisons += 1
        for mu in range(4):
            for nu in range(mu + 1, 4):
                square = [(mu, 1), (nu, 1), (mu, -1), (nu, -1)]
                phase, end = evaluate_path(polar, coarse_root, square, coarse_period)
                assert end == coarse_root
                expected = 9 * n if (mu, nu) == (0, 1) else 0
                assert (phase - expected) % modulus == 0
    return comparisons


def check_annihilator():
    t, a, b = sp.symbols("t a b")
    polynomial = (t - 1) * (t - a) * (t - b)
    coefficients = [
        -(1 + a + b) / 2 - a * b,
        sp.Rational(3, 4) + a + b + a * b,
        -(1 + a + b) / 2,
        sp.Rational(1, 4),
    ]
    assert sp.expand(sum(c * sp.chebyshevt(i, t) for i, c in enumerate(coefficients)) - polynomial) == 0
    for root in (1, a, b):
        assert polynomial.subs(t, root) == 0
    signal = sp.expand(polynomial.subs({a: sp.chebyshevt(9, t), b: sp.chebyshevt(18, t)}, simultaneous=True))
    assert sp.degree(signal, t) == 28
    assert F(4, 2**4 * factorial(4)) - F(324, 18**4 * factorial(4)) == F(5, 486)


if __name__ == "__main__":
    count = sum(check_torus(6, n) for n in range(4))
    check_annihilator()
    print(f"PASS: {count} periodic path/seam comparisons, all six polar plaquettes, exact quartic 5/486, three null rows and nonzero tree signal.")
