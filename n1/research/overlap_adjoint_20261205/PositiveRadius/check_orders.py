"""Exact checks for the two path bounds and their auxiliary finite steps."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod

count = Counter()


def check(key, condition):
    if not condition:
        raise AssertionError((key, count[key]))
    count[key] += 1


def powers():
    p = F(49, 100)
    d = F(1, 64)
    check("shell", 8*p < 4)
    check("gap", F(1, 100) + F(1, 10**6) < d)
    check("mass scalar", 1 - 2*p == F(1, 50))
    check("segment gain", (3-2*F(1, 10**9))/32-2*F(1, 10**9) > F(1, 16))
    for w in (F(j, 512) for j in range(513)):
        if w <= F(1, 8):
            check("short A", F(1, 2) - 2*w >= F(1, 4))
            check("short B", F(1, 2) - (2-p)*w >= F(1, 4))
        if w >= F(1, 8):
            check("long A", F(1, 2) - 2*w + (w-d)*F(3, 2) >= F(-3, 128))
            check("long B", F(1, 2) - (2-p)*w + (w-d)*F(9, 8) > F(9, 100))
    for i, j, k in product(range(48), range(80), range(8)):
        b = i+j+2*k
        cap = F(b, 250)
        if 14*i >= j:
            check("summed local", F(15*k, 16)+F(2*i, 5)-F(3*j, 128) >= cap)
        else:
            check("spatial", F(9*k, 10)+F(9*j, 100)-F(101*i, 100) >= cap)
    check("power A", F(2, 5)/15 - F(3, 128)*F(14, 15) == F(23, 4800))
    check("order loss", F(1, 250) - F(10, 10**6) > F(1, 2000))
    check("high degree", F(9, 10**7) > F(1, 10**9))


def kernels():
    # Each edge uses a matrix with rows in its source and columns in its target.
    # Test a terminal (last target = -1), all functional graphs, unequal widths,
    # nontrivial two-way cycles and trees entering those cycles.
    for sizes in ((2, 3, 4), (3, 2, 3, 2), (2, 3, 2, 2, 2)):
        n = len(sizes)
        edges = []
        for i in range(n):
            possible = {}
            for j in range(-1, n):
                if i == j:
                    continue
                # A terminal has one column. Its conditional probability can
                # be used without a square root, even after integrating leaves.
                width = 1 if j == -1 else sizes[j]
                per = 1 + (2*i + j + 1) % (sizes[i]-1)
                masks = [0] * prod(sizes)
                for a, x in enumerate(product(*(range(z) for z in sizes))):
                    y = x[j] if j != -1 else 0
                    masks[a] = int((x[i] + (i+1)*y + j) % sizes[i] < per)
                mask = sum(z << h for h, z in enumerate(masks))
                bound = F(per, sizes[i])
                check("nonempty", width > 0 and mask.bit_count() == prod(sizes)*bound)
                possible[j] = (mask, bound)
            edges.append(possible)
        for targets in product(*(e.keys() for e in edges)):
            indeg = Counter(targets)
            full = (1 << prod(sizes))-1
            bound = F(1)
            for i, j in enumerate(targets):
                mask, prob = edges[i][j]
                full &= mask
                # A distinguished local leaf pays its entire probability.
                bound *= prob ** (2 if indeg[i] == 0 or j == -1 else 1)
            check("directed bound", F(full.bit_count(), prod(sizes))**2 <= bound)


def first_hits():
    # Membership 0 means outside all disjoint balls. The other possibilities
    # are the labeled balls. Test disjoint expansion, including empty-ball case.
    for balls in range(1, 4):
        for rows in range(balls, 7):
            choices = list(product(range(balls+1), repeat=rows))
            by_first = Counter()
            for xs in choices:
                first = tuple(xs.index(i) if i in xs else -1 for i in range(1, balls+1))
                if -1 in first:
                    check("empty ball", any(i not in xs for i in range(1, balls+1)))
                    continue
                check("different first hits", len(set(first)) == balls)
                by_first[first] += 1
            for first, actual in by_first.items():
                # Deterministic masks on free labels multiply independently.
                expected = prod(1+sum(r < i for r in first)
                                for i in range(rows) if i not in first)
                check("free masks", expected == actual)


def scalars():
    for L in (3, 9, 27, 81):
        for n in range(1, 25):
            # Unit bottom spacing, fixed volume and rho, geometric accounting.
            a = F(1, L**n)
            check("pressure",
                  sum(L**(2*r) for r in range(n)) == F(L**(2*n)-1, L**2-1))
            for forced in (F(0), F(1, 7), F(1), F(9)):
                B = F(0)
                total = F(0)
                for r in range(1, n+1):
                    # Here the linear power is 2 and forcing is geometric.
                    B = B/(2*L**2) + forced*a*F(1, L**(r-1))
                    total += B
                check("single scalar", total <= 2*forced*a)
            h = a/F(n+5)
            for C in (1, F(L, 2)):
                price = F(1)
                g = h/L
                G = min(g, 16*price*g**2)
                check("mass step", C*L*G+2*price*(g+G)**2 <= 16*price*h**2)


if __name__ == "__main__":
    powers()
    kernels()
    first_hits()
    scalars()
    print("PASS", sum(count.values()), "exact assertions", dict(count))
