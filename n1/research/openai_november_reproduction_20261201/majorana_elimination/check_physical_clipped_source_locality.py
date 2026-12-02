"""Exact spectral divisors, odd-region parity and all-degree source sums."""

from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import factorial, prod
from pathlib import Path
from runpy import run_path

import sympy as sp


algebra = run_path(str(Path(__file__).with_name("check_sparse_wilson_majorana_endpoint.py")))
pfaffian, bordered = algebra["pfaffian"], algebra["bordered"]


def check_clipped_divisor():
    s = sp.Rational(1, 4)
    levels = (0, s / 2, s, -2)
    high = {j for j, value in enumerate(levels) if abs(value) >= s}
    rotation = sp.kronecker_product(sp.eye(4) - sp.ones(4) / 2, sp.eye(2))
    pair = sp.Matrix([[0, 1], [-1, 0]])
    omega = sp.diag(pair, pair, pair, pair)
    h = rotation * sp.diag(*(v for v in levels for _ in range(2))) * rotation.T
    identity = sp.eye(8)
    assert h == h.H and rotation.T * rotation == identity
    words = [(), (0, 1), (1, 0), (0, 2, 1, 4), (1, 2, 0, 3, 5, 7), tuple(range(8))]
    count = 0
    for slots in words:
        k = len(slots) // 2
        rows = identity[list(slots), :] if slots else sp.zeros(0, 8)
        native = pfaffian(bordered(omega * h, rows.T, sp.zeros(2*k)))
        frame = rows * rotation
        for z in (0, sp.I/2, 1, sp.Rational(5, 4), 1 - sp.I/2):
            values = [value + sp.I*s*(1-z) for value in levels]
            factor = prod(levels[j]/values[j] for j in high)
            deformed = omega * (h + sp.I*s*(1-z)*identity)
            actual = factor * pfaffian(bordered(deformed, rows.T, sp.zeros(2*k)))
            spectral = 0
            for deleted in combinations(range(len(levels)), k):
                columns = [index for j in deleted for index in (2*j, 2*j+1)]
                term = (-1)**k * frame[:, columns].det()
                for j, value in enumerate(values):
                    if j in high:
                        term *= levels[j] / value if j in deleted else levels[j]
                    elif j not in deleted:
                        term *= value
                spectral += term
            assert sp.cancel(actual - spectral) == 0
            if z == 1:
                assert sp.cancel(actual - native) == 0
                if slots in [(), (0, 1)]:
                    assert bool(actual) == bool(slots)
            count += 1
    return count


def check_region_parity():
    regions = (0, 1, 1, 1, 2, 3, 3, 3)
    entries = sp.zeros(8)
    for i, j in combinations(range(8), 2):
        entries[i, j] = (2*i+3)**(j % 3+1) + i*j + 1
        entries[j, i] = -entries[i, j]
    diagonal = entries.applyfunc(lambda _: 0)
    for i, j in product(range(8), repeat=2):
        if regions[i] == regions[j]:
            diagonal[i, j] = entries[i, j]
    cross = entries - diagonal
    average = sp.zeros(8)
    for labels in product((0, 1), repeat=4):
        block = sp.diag(*(labels[region] for region in regions))
        average += block * entries * (sp.eye(8) - block)
    assert 4 * average == 2**4 * cross
    u = sp.Symbol("u", real=True)
    poly = sp.Poly(pfaffian(diagonal + u * cross), u)
    assert poly.nth(0) == poly.nth(1) == 0 and poly.nth(2) != 0


def check_matching_sums():
    # An exact realization of the positive edge majorant after interpolation.
    sites = (0, 0, 1, 2, 2, 4, 5, 5, 7, 9)
    def edge(i, j):
        return Fraction(1, 2**abs(sites[i] - sites[j]))

    @cache
    def matchings(slots):
        if not slots:
            return Fraction(1)
        i, others = slots[0], slots[1:]
        return sum(edge(i, j) * matchings(others[:a] + others[a+1:])
                   for a, j in enumerate(others))

    count = 0
    for fine_count in (0, 2, 4):
        fine = tuple(range(fine_count))
        terminal = tuple(range(fine_count, fine_count + 6))
        edge_sum = sum(edge(i, j) for i, j in combinations(terminal, 2))
        for degree in (0, 2, 4, 6):
            total = sum(matchings(fine + blade) for blade in combinations(terminal, degree))
            upper = 0
            for crosses in range(0, min(degree, fine_count) + 1, 2):
                pairs = (degree - crosses) // 2
                for attached in combinations(fine, crosses):
                    other = tuple(i for i in fine if i not in attached)
                    upper += (matchings(other)
                              * prod(sum(edge(i, j) for j in terminal) for i in attached)
                              * edge_sum**pairs / factorial(pairs))
            assert total <= upper
            if degree == 0:
                assert total == upper
            count += 1
    return count


def check_pressure():
    v = sp.Symbol("v", positive=True)
    u = sp.Symbol("u", positive=True)
    radial = sp.integrate((u**2-v)**2/u, (u, sp.sqrt(v), 1))
    assert sp.simplify(4*radial - (1-4*v+3*v**2-2*v**2*sp.log(v))) == 0
    assert sp.limit(radial, v, 0) == sp.Rational(1, 4) and radial.subs(v, 1) == 0
    density = 6 * (sp.pi**2/2) / (2*sp.pi)**4
    assert density / 4 == 3/(64*sp.pi**2)
    assert 6 * (sp.pi**2/6)/(2*(2*sp.pi)**4) == 1/(32*sp.pi**2)
    assert Fraction(16, 27) < 1 < Fraction(16, 9)


if __name__ == "__main__":
    divisors = check_clipped_divisor()
    check_region_parity()
    sums = check_matching_sums()
    check_pressure()
    print(f"{divisors} spectral border comparisons, including physical and deformed zeros; "
          f"16 region bipartitions; {sums} marked edge sums; both pressure coefficients passed")
