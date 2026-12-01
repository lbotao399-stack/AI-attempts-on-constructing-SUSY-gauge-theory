"""Finite checks for the spatial Wilson clover and its magnetic source."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import factorial
from pathlib import Path
from runpy import run_path

import mpmath as mp
import sympy as sp


PLANES = tuple(combinations(range(3), 2))


def leaves(center, plane, period):
    """Positive-link identifiers along the four equally oriented clover paths."""
    first, second = (index + 1 for index in plane)
    path = (first, second, -first, -second)
    result = []
    for shift in range(4):
        position = list(center)
        edges = []
        for step in path[shift:] + path[:shift]:
            axis = abs(step) - 1
            if step < 0:
                position[axis] = (position[axis] - 1) % period
            edges.append((tuple(position), axis))
            if step > 0:
                position[axis] = (position[axis] + 1) % period
        assert tuple(position) == center
        result.append(edges)
    return result


def packing_checks():
    for period in range(3, 19):
        coordinates = range(0, 3 * (period // 3), 3)
        assert 25 * len(coordinates)**2 >= period**2
        assert 125 * len(coordinates)**3 >= period**3
        used = set()
        for center in product(coordinates, repeat=3):
            counts = [Counter(edge for leaf in leaves(center, plane, period) for edge in leaf)
                      for plane in PLANES]
            support = set().union(*counts)
            assert used.isdisjoint(support)
            used.update(support)
            for plane_index, frequencies in enumerate(counts):
                private = [edge for edge, count in frequencies.items()
                           if count == 1 and sum(other[edge] for other in counts) == 1]
                assert len(private) == 8, (period, center, plane_index, private)
                offset_axis, edge_axis = ((1, 0), (0, 2), (2, 1))[plane_index]
                base = list(center)
                base[offset_axis] = (base[offset_axis] + 1) % period
                assert (tuple(base), edge_axis) in private
    print('Clover supports, private single-occurrence links and packing densities: N=3..18')


def spin_checks():
    source = Path(__file__).resolve().parents[1] / 'wilson_compact_ward_root' / 'verify_ward.py'
    gamma, (bivectors, _, _) = run_path(str(source))['spin_data']()
    electric, magnetic = bivectors[:3], bivectors[3:]
    for left in magnetic:
        assert left * left == -sp.eye(4) and gamma[0] * left * gamma[0] == left
        for right in electric:
            assert gamma[0] * right * gamma[0] == -right and sp.trace(left * right) == 0
    for left, right in combinations(magnetic, 2):
        assert left * right + right * left == sp.zeros(4)
    metric = sp.Matrix([[4, 1, 2], [1, 3, 0], [2, 0, 5]])
    curvatures = sp.Matrix([[1, 2, -1], [0, 1, 3], [2, -1, 1]])  # plane rows and color columns
    gram = curvatures * metric * curvatures.T
    contraction = sum((gram[i, j] * magnetic[i] * magnetic[j].H
                       for i, j in product(range(3), repeat=2)), sp.zeros(4))
    assert contraction == sp.trace(gram) * sp.eye(4)
    print('Source gamma frame: mixed parity/trace, magnetic square and full color Gram contraction')


def fock_checks():
    # The diagonal Wilson block on two modes, with a nonzero skew pairing.
    annihilator = sp.Matrix([[0, 1], [0, 0]])
    modes = [sp.kronecker_product(annihilator, sp.eye(2)),
             sp.kronecker_product(sp.diag(1, -1), annihilator)]
    pairing = sp.eye(4) + sp.Rational(2, 3) * modes[0] * modes[1]
    # Ordered states 00, 01, 10, 11. The middle factor multiplies empty-mode eigenvalues.
    density = pairing * sp.diag(6, 2, 3, 1) * pairing.H
    # Conjugate the purported anticommutator by the square root of the density on both sides.
    for i, left in enumerate(modes):
        for j, right in enumerate(modes):
            product_sum = left * density * right.H + density * right.H * density.inv() * left * density
            assert product_sum == (sp.Rational(1, (2, 3)[i]) * density if i == j else sp.zeros(4))
    print('Complete two-mode Fock density: single-field anticommutator for nonzero pairing')


def haar_checks():
    # Disk-integrated I_0(s sqrt(1-r^2)) and the normalized S^3 partition 2 I_1(s)/s.
    for k in range(15):
        lhs = Fraction(1, 4**k * factorial(k)**2 * (k+1))
        rhs = Fraction(1, 4**k * factorial(k) * factorial(k+1))
        assert lhs == rhs
    # Verify the Im-quaternion chart Jacobian on each hemisphere by the metric determinant lemma.
    a, b, c = sp.symbols('a b c', real=True)
    v = sp.Matrix([a, b, c])
    r2 = v.dot(v)
    assert sp.factor((sp.eye(3) + v*v.T/(1-r2)).det() * (1-r2)) == 1
    with mp.workdps(45):
        for beta in (4, 9, 32, 128, 512):
            ratios = [2*mp.exp(mp.mpf(beta)/2)*mp.besseli(l+1, mp.mpf(beta)/2)/mp.besseli(l+1, beta)
                      for l in range(33)]
            assert all(first > second for first, second in zip(ratios, ratios[1:]))
            assert ratios[0] < mp.sqrt(8)
    print('Exact Haar disk coefficients and hemisphere Jacobian; numerical Bessel ratios for 33 spins')


def multiple_site_checks():
    for period, pattern in ((7, [(0, 0, 0), (3, 0, 1)]),
                            (10, [(0, 0, 0), (3, 3, 0), (0, 6, 4)])):
        sites = set(product(range(period), repeat=3))
        reference_cube = tuple(product(range(-1, 2), repeat=3))

        def shifted(shape, offset):
            return {tuple((x+y) % period for x, y in zip(point, offset)) for point in shape}

        cubes = set().union(*(shifted(reference_cube, point) for point in pattern))
        assert len(cubes) == 27 * len(pattern)
        conflicts = {offset for offset in sites if not cubes.isdisjoint(shifted(cubes, offset))}
        predicted = {tuple((x-y+s) % period for x, y, s in zip(i, j, delta))
                     for i in pattern for j in pattern for delta in product(range(-2, 3), repeat=3)}
        assert conflicts == predicted and len(conflicts) <= 125 * len(pattern)**2
        remaining = sites.copy()
        retained = 0
        while remaining:
            remaining -= shifted(conflicts, min(remaining))
            retained += 1
        assert retained * len(conflicts) >= len(sites)
    print('Multiple-site entropy packing: exact conflicts and number of disjoint translates')


if __name__ == '__main__':
    packing_checks()
    spin_checks()
    fock_checks()
    haar_checks()
    multiple_site_checks()
