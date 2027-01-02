#!/usr/bin/env python3
"""Exact small tori for retained.md, conditional.md and flat-modes.md.

The binary tetrahedral test fields need not be admissible. They test
ordered changes of variables and geometry, not a small-curvature estimate.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_large import group, inverse, multiply, one, ordered, step

axes = range(4)
faces = list(combinations(axes, 2))


def root(x):
    return tuple(2*u+1 for u in x)


def cell(y, n):
    return tuple(((v-1) % (2*n))//2 for v in y)


def travel(U, z, word, side):
    value = one
    for i in word:
        value = multiply(value, U[z, i])
        z = step(z, i, 1, side)
    return value, z


def square(U, z, i, j, side):
    return multiply(travel(U, z, (i, j), side)[0], inverse(travel(U, z, (j, i), side)[0]))


def gauge(U, T, side):
    return {(z, i): ordered((T[z], v, inverse(T[step(z, i, 1, side)])))
            for (z, i), v in U.items()}


def lift(U, V, side):
    result = U.copy()
    for (x, i), v in V.items():
        result[root(x), i] = multiply(v, inverse(U[step(root(x), i, 1, side), i]))
    return result


def check(n):
    side = 2*n
    sites = list(product(range(n), repeat=4))
    vertices = list(product(range(side), repeat=4))
    rng = Random(2040+n)
    U = {e: rng.choice(group) for e in product(vertices, axes)}
    V = {e: rng.choice(group) for e in product(sites, axes)}

    def retain(F):
        return {(x, i): travel(F, root(x), [i, i], side)[0] for x, i in V}

    fixed = lift(U, V, side)
    assert retain(fixed) == V and lift(U, retain(U), side) == U
    T = {y: rng.choice(group) for y in vertices}
    t = {x: T[root(x)] for x in sites}
    assert gauge(fixed, T, side) == lift(gauge(U, T, side), gauge(V, t, n), side)

    first = {(root(x), i) for x, i in V}
    second = {(step(z, i, 1, side), i) for z, i in first}
    assert first.isdisjoint(second) and len(first) == len(second) == 4*n**4

    # The value along the root path is exactly the required gauge rotation.
    paths, tree, T = {}, set(), {}
    for x in sites:
        for bits in product([0, 1], repeat=4):
            path = tuple(i for i in axes if bits[i])
            value, z = travel(fixed, root(x), path, side)
            assert z not in paths and cell(z, n) == x
            paths[z], T[z] = path, value
            if path:
                tree.add((step(z, path[-1], -1, side), path[-1]))
    rotated = gauge(fixed, T, side)
    assert retain(rotated) == V
    assert all(rotated[e] == one for e in tree)
    assert len(tree) == 15*n**4 and first <= tree and tree.isdisjoint(second)
    free = set(rotated)-tree-second
    assert Counter(cell(z, n) for z, i in free) == {x: 45 for x in sites}
    reference = {(z, i): V[cell(z, n), i] if i in paths[z] else one for z, i in rotated}
    assert retain(reference) == V and all(reference[e] == rotated[e] for e in tree | second)
    copies, incidents = Counter(), Counter()
    for z, (i, j) in product(vertices, faces):
        x = cell(z, n)
        p = square(fixed, z, i, j, side)
        assert square(rotated, z, i, j, side) == ordered((T[z], p, inverse(T[z])))
        g = square(reference, z, i, j, side)
        if i in paths[z] and j in paths[z]:
            assert g == square(V, x, i, j, n)
            copies[x, i, j] += 1
        else:
            assert g == one
        for e in [(z, i), (step(z, i, 1, side), j), (step(z, j, 1, side), i), (z, j)]:
            incidents[e] += 1
            assert cell(e[0], n) in (x, step(x, i, 1, n), step(x, j, 1, n))
    assert len(copies) == 6*n**4 and set(copies.values()) == {4}
    assert incidents == {e: 6 for e in U}

    # Check each actual adjacent interchange, including its base cell.
    costs = Counter()
    for z, i in free:
        x = cell(z, n)
        start = root(x)
        before = list(paths[z]) + [i]
        if i in paths[z]:
            after = [i, i] + [j for j in paths[z] if j != i]
        else:
            after = sorted(before)
        assert travel(rotated, start, before, side)[0] == rotated[z, i]
        assert travel(rotated, start, after, side)[0] == reference[z, i]
        swaps = 0
        for k, d in enumerate(after):
            m = before.index(d, k)
            while m > k:
                prefix, base = travel(rotated, start, before[:m-1], side)
                assert cell(base, n) == x
                p = square(rotated, base, *before[m-1:m+1], side)
                old = travel(rotated, start, before, side)
                before[m-1], before[m] = before[m], before[m-1]
                new = travel(rotated, start, before, side)
                assert old[1] == new[1]
                assert multiply(old[0], inverse(new[0])) == ordered((prefix, p, inverse(prefix)))
                swaps += 1
                m -= 1
        assert before == after and swaps <= (6 if i in paths[z] else 3)
        costs[swaps] += 1
    assert max(costs) == 6

    seam = (0, 0, 0, 2)
    axis = [(0, 2, 0, 0), (0, 0, 2, 0), seam]
    assert [ordered((seam, a, inverse(seam))) for a in axis] == [inverse(axis[0]), inverse(axis[1]), seam]
    cut = tuple((i+1) % n for i in axes)
    flat = {(z, i): seam if z[i] == root(cut)[i] else one for z, i in U}
    kept = retain(flat)
    assert kept == {(x, i): seam if x[i] == cut[i] else one for x, i in V}
    assert all(square(flat, z, i, j, side) == one for z, (i, j) in product(vertices, faces))
    for j in axes:
        for color in range(3):
            sign = 1
            x = sites[0]
            for _ in range(n):
                if x[j] == cut[j]:
                    sign *= -1
                if kept[x, j] == seam and color != 2:
                    sign *= -1
                x = step(x, j, 1, n)
            assert sign == (1 if color != 2 else -1)
    for x, i, j in product(sites, axes, axes):
        if i == j:
            continue
        e = step(root(x), i, 1, side), j
        assert e not in first | second
        # Only six squares change. Their scalar coordinate fixes the radius.
        g = rng.choice(group[0:16])
        old = flat[e]
        flat[e] = multiply(g, old)
        assert square(flat, root(x), i, j, side)[0] == g[0]
        for k in axes:
            if k != j:
                for base in (e[0], step(e[0], k, -1, side)):
                    assert square(flat, base, k, j, side)[0] == g[0]
        flat[e] = old
    print(f"N={n}: {len(tree)} tree, {len(second)} straight, {len(free)} free edges, "
          f"{sum(copies.values())} nontrivial reference positions, {12*n**4} marks")


def constants():
    eps = Q(1, 2**20)
    assert Q(1, 16383)+24*eps < Q(1, 2**13)
    assert Q(1, 64)+Q(48, 8192) < Q(1, 8)
    assert 4*6*2*45*12**2 == 311040 < 2**20
    assert Q(2**10, 2**13) == Q(1, 8)
    assert 2*(Q(3, 4)-Q(1, 8)-Q(1, 4)) == Q(3, 4)
    assert Q(1, 4)*Q(4, 3) == Q(1, 3)
    assert Q(1, 8)-Q(24, 3*96) == Q(1, 24)
    print("Weighted derivative, square count and tilt constants checked")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    for n in [1, 2, 3]:
        check(n)
    constants()
