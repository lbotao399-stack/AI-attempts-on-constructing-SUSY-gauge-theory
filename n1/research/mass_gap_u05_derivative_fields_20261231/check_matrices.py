"""Exhaustive small integer checks, independent of Lean and of the SU(2) estimates."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def check(condition, witness):
    if not condition:
        raise SystemExit(f"FAIL {witness}")


def rank(rows):
    """Column rank from rational elimination. No determinants in this reference."""
    a = [list(map(Fraction, row)) for row in rows]
    k = 0
    for j in range(len(a[0])):
        p = next((i for i in range(k, len(a)) if a[i][j]), None)
        if p is None:
            continue
        a[p], a[k] = a[k], a[p]
        for i in range(k + 1, len(a)):
            if not a[i][j]:
                continue
            t = a[i][j] / a[k][j]
            a[i] = [x - t*y for x, y in zip(a[i], a[k], strict=True)]
        k += 1
    return k


def det(a):
    if not a:
        return 1
    return sum((-1)**i * row[0] * det([r[1:] for k, r in enumerate(a) if k != i])
               for i, row in enumerate(a))


def vanish(columns, m, marked=()):
    return all(not det([row[:len(marked)] + tuple(row[j + len(marked)] for j in chosen)
                        for row in zip(*marked, *columns, strict=True)])
               for chosen in combinations(range(len(columns)), m - len(marked)))


def select(a, subset):
    return tuple(a[i] for i in subset)


def exhaustive():
    """All 3 by 2 systems with a target column and entries from {-1,0,1}."""
    columns = list(product(range(-1, 2), repeat=3))
    totals = Counter()
    misses = 0
    sharp = set()
    for a, b in product(columns, repeat=2):
        ordinary_rank = rank(zip(a, b, strict=True))
        panels = []
        for m in (1, 2, 3):
            for s in combinations(range(3), m):
                parts = [select(a, s), select(b, s)]
                if vanish(parts, m):
                    panels.append((m, s, parts))
        for t in columns:
            possible = rank(zip(a, b, t, strict=True)) == ordinary_rank
            bad = [m for m, s, parts in panels if not vanish(parts, m, (select(t, s),))]
            check(possible == (not bad), (a, b, t, "all sizes"))
            check(possible == (ordinary_rank + 1 not in bad), (a, b, t, "actual rank"))
            if bad:
                check(min(bad) <= ordinary_rank + 1, (a, b, t, "certificate size"))
                if min(bad) == ordinary_rank + 1:
                    sharp.add(ordinary_rank)
                if 3 not in bad:
                    misses += 1
            totals[ordinary_rank, possible] += 1
    check(sum(totals.values()) == 3**9 and misses > 0 and sharp == {0, 1, 2}, totals)
    print("rank, solvable, inconsistent")
    for d in sorted(sharp):
        print(d, totals[d, True], totals[d, False])
    print("cases", sum(totals.values()), "misses using only nominal size", misses)


def relation():
    # Complex integer products in this example are exact in binary floating point.
    a = [(1, 1j), (1j, -1)]
    target = [0, 1]
    c = [-1j, 1]
    dot = lambda x, y: sum(i*j for i, j in zip(x, y, strict=True))
    check(all(dot(c, col) == 0 for col in zip(*a, strict=True)), "left relation")
    check(dot(c, target) == 1 and dot([z.conjugate() for z in c], (1, 1j)) != 0,
          "complex linearity")
    check(det(a) == 0 and det([(0, 1), (1, 1j)]) != 0, "border")
    print("complex unit residual detected")


def order():
    def row(i):
        return 1, i % 2

    for i in range(200):
        check(det([row(i), row(i)]) == 0, i)
        check(det([row(2*i), row(2*i+1)]) == 1, i)
    for n in (0, 1, 2, 10, 1000, 10**9):
        check((n+1)*Fraction(1, n+1) == 1, n)
    print("period oscillation and divergent coefficient examples checked")


if __name__ == "__main__":
    exhaustive()
    relation()
    order()
