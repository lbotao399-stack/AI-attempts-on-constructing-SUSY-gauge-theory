"""Exact checks for angular clipping, the sparse repair and physical-clock bounds."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from pathlib import Path
from runpy import run_path

import sympy as sp


def check_clipping():
    checks = 0
    for levels in product((Q(0), Q(1, 5), Q(1), Q(5)), repeat=4):
        for cutoff in (Q(1, 4), Q(1, 2), Q(2)):
            comasses = [prod(sorted(levels)[k:]) for k in range(5)]
            clipped = prod(max(cutoff, value) for value in levels)
            assert max(cutoff**k * f for k, f in enumerate(comasses)) == clipped
            for k, f in enumerate(comasses):
                assert f <= clipped / cutoff**k
            checks += 1
    return checks


def check_row_partitions():
    pfaffian = run_path(str(Path(__file__).with_name(
        'check_sparse_wilson_majorana_endpoint.py')))['pfaffian']
    for j in range(1, 5):
        n = 2*j
        data = sp.Matrix(n, n, lambda i, k: ((i+1)*(k+7)**2 + 3*i*k) % 13)
        skew = data-data.T
        signed_sum = 0
        for left in combinations(range(n), j):
            right = tuple(i for i in range(n) if i not in left)
            inversions = sum(i > k for i in left for k in right)
            signed_sum += (-1)**inversions * skew.extract(left, right).det()
        assert 2**j*pfaffian(skew) == (-1)**(j*(j-1)//2)*signed_sum


def check_mass_plane():
    variable = sp.symbols("lambda", real=True)
    def plane(s):
        return sp.Matrix([
            [s**-4, 1/(2*s**6)-variable/(3*s**3)],
            [1/(2*s**6)-variable/(3*s**3), 35/(64*s**8)-variable/(5*s**5)+variable**2/(6*s**2)]])
    unit = plane(sp.Integer(1))
    forms = [unit, unit/16-plane(sp.Integer(8)), 1024*unit-plane(sp.Rational(1, 2))]
    discriminants = [-sp.Rational(347, 7200), -sp.Rational(75118949495, 576460752303423488),
                     -sp.Rational(701950255104, 25)]
    for form, target in zip(forms, discriminants):
        det = sp.Poly(form.det(), variable)
        assert form[0, 0] > 0 and det.degree() == 2 and det.LC() > 0
        assert det.discriminant() == target < 0


def check_sparse_repair():
    # Open axes 1,2,3 are spatial and axis 4 is time. Only two spatial links
    # differ from identity in this fixture. Other spatial links remain free in the proof.
    sides = (3, 2, 2, 2)
    sites = list(product(*(range(side) for side in sides)))
    root = (1, 0, 0, 0)
    def step(x, axis, delta):
        y = list(x)
        y[axis] += delta
        return tuple(y)
    def square(word):
        x = root
        signed_edges = []
        for axis, delta in word:
            y = step(x, axis, delta)
            assert y in sites
            signed_edges.append(((x if delta == 1 else y, axis), delta))
            x = y
        assert x == root
        return signed_edges
    loops = [square(((0, 1), (1, 1), (0, -1), (1, -1))),
             square(((0, -1), (2, 1), (0, 1), (2, -1)))]
    assert len({edge for loop in loops for edge, _ in loop}) == 8
    rotations = [sp.diag(1, -1, -1), sp.diag(-1, 1, -1)]
    values = {loop[0][0]: rotation for loop, rotation in zip(loops, rotations)}
    gram = sp.zeros(3)
    for loop, rotation in zip(loops, rotations):
        holonomy = sp.eye(3)
        for edge, sign in loop:
            q = values.get(edge, sp.eye(3))
            holonomy *= q if sign == 1 else q.T
        assert holonomy == rotation
        gram += (sp.eye(3)-holonomy).T*(sp.eye(3)-holonomy)
    assert gram == sp.diag(4, 4, 8)
    for color in range(3):
        size = len(sites)
        form = sp.zeros(size)
        for i, x in enumerate(sites):
            for axis in range(4):
                y = step(x, axis, 1)
                if y not in sites:
                    continue
                row = sp.zeros(1, size)
                row[i] = 1
                row[sites.index(y)] = -values.get((x, axis), sp.eye(3))[color, color]
                form += row.T*row/2
        # Exact rational LDL pivots check the stated fixture's strictly positive floor.
        shifted = form - sp.eye(size)/(300*size)
        for i in range(size):
            pivot = shifted[i, i]
            assert pivot > 0
            tail = slice(i+1, size)
            shifted[tail, tail] -= shifted[tail, i] * shifted[i, tail] / pivot


def check_exponents():
    high = Q(4096, 36)
    lower = Q(64, 3)
    assert high-lower == Q(832, 9) > 90
    assert high-2*lower == Q(640, 9) > 70
    assert high-2*(lower+30) == Q(100, 9) > 10
    assert Q(64, 27)-Q(4, 3) == Q(28, 27)
    for j in range(1, 12):
        m, side = 3**j, 3**(5*j)
        assert m**5 * 3**j == m*side
        assert m*side % 2 == 1
    for z, larger in ((Q(1, 16), Q(1, 8)), (Q(1, 8), Q(1, 5)), (Q(1, 5), Q(9, 40))):
        assert 0 < z/larger < 1 and 4*larger < 1
        assert (1+z)/z == 1+1/z


if __name__ == '__main__':
    clips = check_clipping()
    check_row_partitions()
    check_mass_plane()
    check_sparse_repair()
    check_exponents()
    print(f"{clips} exact clipping maxima; four ordered Pfaffian row partitions, three "
          "mass-Gram discriminants, eight spatial repair links, 72 positive Neumann "
          "pivots, relative-error exponents and odd terminal periods passed")
