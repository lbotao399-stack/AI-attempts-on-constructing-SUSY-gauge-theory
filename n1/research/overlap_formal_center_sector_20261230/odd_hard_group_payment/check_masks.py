"""Independent packing, ownership and attachment counts over rational weights."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import factorial, prod
import json

FLAGS = frozenset({0, 1, 2, 3})
# Membership encoded by intersection with FLAGS. Sites 4,... are unflagged.
bases = tuple(map(frozenset, [[0, 4], [1, 5], [2, 6], [3, 7],
                              [0, 1, 8], [2, 3, 4], [0, 2, 9], [1, 3, 9],
                              [0, 1, 2, 3, 10]]))
weights = [F(i+1, 64) for i in range(len(bases))]
labels = tuple(map(frozenset, [[0, 2, 11], [0, 12], [1, 2, 13],
                               [3, 11], [1, 13]]))
values = [F(2), F(3, 2), F(1), F(1, 2), F(1, 3)]


def complete():
    # Independent unrestricted enumeration. Remainder flags must be empty.
    for n in range(1, len(FLAGS)+1):
        for I in combinations(range(len(bases)), n):
            S = frozenset().union(*(bases[i] for i in I))
            if S >= FLAGS and len(S) == sum(len(bases[i]) for i in I):
                yield I


@lru_cache(None)
def walk(occupied):
    if occupied >= FLAGS:
        return F(1)
    v = min(FLAGS-occupied)
    return sum((weights[i]*walk(occupied | S) for i, S in enumerate(bases)
                if v in S and not occupied & S), F(0))


def owner(I, a):
    x = min(labels[a] & FLAGS)
    i, = [i for i in I if x in bases[i]]
    return i


def check(I):
    # Merge direct occurrence supports and compare with first-flag stars.
    def merged(sets):
        z = []
        for S in sets:
            keep = []
            for T in z:
                if T & S:
                    S = S | T
                else:
                    keep.append(T)
            z = keep+[S]
        return frozenset(z)

    h = {i: sum((a for j, a in enumerate(values) if owner(I, j) == i), F())
         for i in I}
    assert sum(h.values()) == sum(values)
    H = max(sum(a for j, a in enumerate(values) if v in labels[j]) for v in FLAGS)
    assert all(h[i] <= H*len(FLAGS & bases[i]) for i in I)
    checked = mixed = 0
    for n in range(6):
        plain, point, unpoint = F(), F(), F()
        by_owner = {}
        for seq in product(range(len(labels)), repeat=n):
            block = tuple(tuple(j for j in seq if owner(I, j) == i) for i in I)
            flat = [bases[i] for i in I]+[labels[j] for j in seq]
            stars = [bases[i].union(*(labels[a] for a in group))
                     for i, group in zip(I, block)]
            assert merged(flat) == merged(stars)
            checked += 1
            # Site 12 hit by unmarked label 1, marked label 0 also at owner of 0.
            mixed += (0 in seq and 1 in seq and 12 not in labels[0])
            w = prod(values[j] for j in seq)
            by_owner[block] = by_owner.get(block, F())+F(w, factorial(n))
            plain += w
            point += w*seq.count(1)
            unpoint += w*(1 in seq)
        for block, w in by_owner.items():
            assert w == prod(F(prod(values[j] for j in g), factorial(len(g)))
                             for g in block)
        assert plain == sum(values)**n
        assert point == (n*values[1]*sum(values)**(n-1) if n else F(0))
        assert unpoint <= point
    return checked, mixed


if __name__ == "__main__":
    assert __debug__
    families = list(complete())
    mass = sum(prod(weights[i] for i in I) for I in families)
    R = max(sum(w for S, w in zip(bases, weights) if v in S) for v in FLAGS)
    assert walk(frozenset()) == mass <= R <= 1
    checked, mixed = map(sum, zip(*(check(I) for I in families)))
    assert mixed > 0
    # Multiplying per failure instead of per actual covering flag fails.
    assert (F(1, 2)*values[0]**4/factorial(4) >
            F(1, 2)**4*values[0]**4/factorial(4))
    print(json.dumps(dict(packings=len(families), mass=str(mass), cap=str(R),
                          words=checked, mixed=mixed),
                     sort_keys=True, separators=(",", ":")))
