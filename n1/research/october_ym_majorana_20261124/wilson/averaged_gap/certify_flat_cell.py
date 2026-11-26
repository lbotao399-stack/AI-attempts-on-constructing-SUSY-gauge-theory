"""Exact comparison of the expected centered cell Gram matrix with the flat cell projection."""

from itertools import combinations, permutations, product
from math import factorial, comb
from collections import Counter
from fractions import Fraction
import sympy as sp


def actual_paths(k):
    for axes in combinations(range(4), k):
        for signs in product((-1, 1), repeat=k):
            for steps in permutations(zip(axes, signs)):
                site = [0] * 4
                edges = set()
                for axis, sign in steps:
                    after = site.copy()
                    after[axis] += sign
                    edges.add((tuple(site), tuple(after)))
                    site = after
                yield frozenset(edges)


q = sp.symbols('q')
paths = [list(actual_paths(k)) for k in range(5)]
assert [len(row) for row in paths] == [1, 8, 48, 192, 384]
rows = []
for k, first in enumerate(paths):
    row = []
    p = first[0]
    for j, second in enumerate(paths):
        counts = [0] * 9
        for path in second:
            counts[len(p ^ path)] += 1
        row.append(sum(sp.Rational(c, len(second)) * q**h for h, c in enumerate(counts)))
    rows.append(row)
B = sp.Matrix(rows)
assert B == B.T
assert B.subs(q, 0) == sp.diag(*[sp.Rational(1, len(row)) for row in paths])
assert B.subs(q, 1) == sp.ones(5)


def bernstein(poly):
    p = sp.Poly(poly, q)
    degree = p.degree()
    return [sum(p.nth(j)*sp.Rational(comb(i, j), comb(degree, j))
                for j in range(i+1)) for i in range(degree+1)]


def certificate(scale):
    comparison = B - sp.ones(5)/scale
    for k in range(1, 6):
        det = sp.factor(comparison[:k,:k].det(method='domain-ge'))
        p = sp.Poly(det, q)
        powers = zeros = 0
        while p.eval(1) == 0:
            p = p.exquo(sp.Poly(1-q, q))
            powers += 1
        while p.eval(0) == 0:
            p = p.exquo(sp.Poly(q, q))
            zeros += 1
        bounds = bernstein(p.as_expr())
        print('minor', k, 'power of q', zeros, 'power of (1-q)', powers, 'residual degree', p.degree(),
              'smallest Bernstein coefficient', min(bounds))
        assert min(bounds) > 0
    return comparison


if __name__ == '__main__':
    certificate(633)
    loads = Counter()
    for k, layer in enumerate(paths):
        for path in layer:
            for edge in path:
                loads[edge] += Fraction(k, factorial(k))
    by_depth = sorted({(sum(abs(v) for v in edge[0]), value) for edge, value in loads.items()})
    assert by_depth == [(0,27),(1,Fraction(13,3)),(2,Fraction(5,3)),(3,1)]
    assert len(loads) == 216
    mean = sum(Fraction(comb(4,k)*2**k, 81*(243*factorial(k)+1)) for k in range(5))
    assert mean >= Fraction(1,732)
    print('All internal directed edge loads by root distance:', by_depth)
    print('Exact Haar penalty mean after intermediate square completion:', mean)
    print('Uniform cap gaps, flat noise and arbitrary-field Haar:',
          Fraction(3,5)*(Fraction(1,1900)-Fraction(1,2592)),
          Fraction(3,5)*(Fraction(1,1464)-Fraction(1,2592)))
