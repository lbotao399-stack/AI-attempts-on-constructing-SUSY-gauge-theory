"""Exhaust the polynomial divergence maps needed by the two-point theorem."""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from ward_pairs import (Stresses, axes, pairs, multisets, current, currents,
                        stress, combine, dot, tensor_column)


def first(v):
    return [dot([v[i][j] for i in axes]) for j in axes]


def second(v):
    return [dot(v[i]) for i in axes]


def check():
    singles = 0
    for r in range(2, 7):
        for mono in multisets(axes, r):
            assert dot(current({mono: 1}, r)) == {mono: 1}
            for a in axes:
                b = [{mono: 1} if i == a else {} for i in axes]
                v = stress(b, r)
                assert first(v) == second(v) == b
                assert all(v[i][j] == v[j][i] for i, j in pairs)
                singles += 1
    for a, h in pairs:
        b = [{} for _ in axes]
        b[a] = {(h,): 1}
        b[h] = {(a,): 1}
        assert first(stress(b, 1)) == b
    try:
        stress([{(1,): 1}, {}, {}, {}], 1)
    except ValueError:
        pass
    else:
        raise AssertionError("missed an antisymmetric first jet")

    joint = 0
    for r in (2, 4):
        for a, h in product(axes, repeat=2):
            for mono in multisets(axes, r-1):
                v = [[{} for _ in axes] for _ in axes]
                v[a][h] = {mono: 1}
                b, c = first(v), second(v)
                u = currents(b, c, r)
                assert first(u) == b and second(u) == c
                joint += 1

    for r, size, rank in [(1, 55, 55), (3, 550, 540), (5, 1925, 1736)]:
        op = Stresses(r)
        assert op.size == size and len(op.pivots) == rank
        for a, b in multisets(pairs, 2):
            for m in multisets(axes, r-1):
                v = tensor_column((a, b, m))
                u = op.solve(v)
                image = {}
                for col, val in u.items():
                    image = combine(image, tensor_column(col), val)
                assert image == v
        print("two stresses: degree", r, "columns", size, "rank", rank)
    print(singles, "stress RHS and", joint, "two-current columns passed")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
