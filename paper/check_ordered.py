#!/usr/bin/env python3
"""Exact tests of the site average, insertion order and index selection.

Use one color per site in a three-site algebra. These rational matrices
test the linear algebra only. No realization by gauge links is assumed.
The full three-color single-site test is in check_finite.py.
"""
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path
import sys

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_finite import exponential, multiply, parity
from check_reflection import C, G


def add(*terms):
    out = {}
    for poly in terms:
        for mask, coeff in poly.items():
            out[mask] = out.get(mask, 0) + coeff
    return {mask: x for mask, x in out.items() if x}


def scale(x, poly):
    return {m: x*y for m, y in poly.items() if x*y}


def ordered(terms):
    out = {0: 1}
    for term in terms:
        out = multiply(out, term)
    return out


n = 12
full = (1 << n) - 1
charge = sp.diag(C, C, C)
grade = sp.diag(G, G, G)
auxiliary = exponential(-charge)


@lru_cache(None)
def pairing(mask):
    left = [j for j in range(n) if not mask >> j & 1]
    right = [j for j in range(n) if mask >> j & 1]
    return full ^ mask, parity(left+right)


def integrate_first(weight, poly):
    out = {}
    for mask, coeff in poly.items():
        complement, sign = pairing(mask & full)
        value = sign * coeff * weight.get(complement, 0)
        rest = mask >> n
        out[rest] = out.get(rest, 0) + value
    return {mask: x for mask, x in out.items() if x}


def fields(site, shifted):
    # Before averaging use sigma = xi + lambda. The first n slots hold xi.
    g = []
    for i in range(4*site, 4*site+4):
        g.append({1 << i: 1, 1 << (i+n): 1} if shifted else {1 << i: 1})
    for i, j in [(0, 1), (3, 2)]:
        pair = scale(2, multiply(g[i], g[j]))
        g.append(pair if shifted else add(pair, {0: -2}))
    return g


def matrices():
    one = sp.eye(n)
    yield "unit", one
    yield "index +4", sp.diag(0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1)
    yield "index -4", sp.diag(1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1)
    yield "paired kernel", sp.diag(0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1)
    # All three sites mix. The two spin doublets have opposite chirality.
    R = sp.Matrix([[0, 1, 2], [1, 0, 1], [2, 1, 0]])
    A = sp.kronecker_product(sp.Matrix([[0, 1], [-1, 0]]), sp.eye(2))
    K = sp.kronecker_product(R, A)
    yield "mixed", (one+K).inv()


def check_projection(laws, shifted, physical, labels):
    # Every row mixes two fields of the same parity with distinct charges.
    # Coefficients are reduced modulo the cyclotomic polynomial, so the
    # test compares exact roots of unity and never evaluates a float.
    z = sp.Symbol("z")
    checks = 0
    for sites in [(), (0,), (0, 1), (0, 1, 2)]:
        length = len(sites)+1
        modulus = sp.cyclotomic_poly(4*length, z)
        for indices in product([(4, 5), (0, 2), (1, 3)], repeat=len(sites)):
            for name, (weight, index) in laws.items():
                assert index % 4 == 0
                values = []
                for r in range(length):
                    def rotated(i, j):
                        return scale(z**((r*labels[j]) % (4*length)), shifted[i][j])

                    before = ordered(add(rotated(i, a), scale(2+i, rotated(i, b)))
                                     for i, (a, b) in zip(sites, indices))
                    after = integrate_first(auxiliary, before)
                    values.append(integrate_first(weight, after).get(0, sp.S.Zero)/auxiliary[full])
                direct = ordered(add(physical[i][a], scale(2+i, physical[i][b]))
                                 for i, (a, b) in zip(sites, indices))
                total = integrate_first(weight, direct).get(0, 0)
                assert values[0] == total
                for q in range(-(len(sites)//2), len(sites)//2+1):
                    projection = sum(z**((-4*q*r) % (4*length))*v for r, v in enumerate(values))
                    expected = length*total if index == 4*q else 0
                    assert sp.rem(projection-expected, modulus, z) == 0, (name, sites, indices, q)
                    checks += 1
    print(f"PASS {checks} projections of mixed rows at exact roots of unity")


def check():
    assert C[0, 1] == C[3, 2] == 1
    physical = [fields(j, False) for j in range(3)]
    shifted = [fields(j, True) for j in range(3)]
    labels = [1, 1, -1, -1, 2, -2]
    laws = {}
    for name, D in matrices():
        assert D+D.H == 2*D.H*D and charge*D == D.T*charge and grade*D == D.H*grade
        index = (grade*(sp.eye(n)-D)).trace()
        weight = exponential(charge*D)
        laws[name] = weight, index
        assert (full not in weight) == (D.det() == 0)
    seen = {name: 0 for name in laws}
    words = 0
    for k in range(4):
        for sites in permutations(range(3), k):
            for m in product(range(6), repeat=k):
                before = ordered(shifted[x][i] for x, i in zip(sites, m))
                after = ordered(physical[x][i] for x, i in zip(sites, m))
                assert integrate_first(auxiliary, before) == scale(auxiliary[full], after)
                q = sum(labels[i] for i in m)
                for name, (weight, index) in laws.items():
                    value = integrate_first(weight, after).get(0, 0)
                    if value:
                        assert q == index
                        seen[name] += 1
                words += 1
    assert all(seen.values()) and words == 1+18+216+1296
    # At coincidence the contraction between factors survives. If it is
    # dropped the product has a nonzero integral of chirality two at index zero.
    def same_site(i, j):
        before = multiply(shifted[0][i], shifted[0][j])
        after = multiply(physical[0][i], physical[0][j])
        joint = integrate_first(auxiliary, before)
        assert joint == scale(auxiliary[full], add(after, {0: C[j, i]}))
        weight = laws["unit"][0]
        assert integrate_first(weight, joint) == {}
        return integrate_first(weight, after)[0]/weight[full]

    assert same_site(0, 1) == 1 and same_site(1, 0) == -1
    print(f"PASS {words} ordered products, {len(laws)} rational matrices, both contact signs")
    print("Nonzero integrals", seen)
    check_projection(laws, shifted, physical, labels)


if __name__ == "__main__":
    check()
