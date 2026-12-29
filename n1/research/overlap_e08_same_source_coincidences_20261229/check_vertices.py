"""Exact exposed-root, ternary overlap and width-growth checks."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def check(ok):
    if not ok:
        raise ValueError("vertex check failed")


def rotations():
    turns = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
    total = removed = kept = 0
    # One term paired with a conjugate or two pairs on one copy.
    for mask in range(8):
        steps = tuple(product(*(turns[:1] if mask >> i & 1 else turns for i in range(3))))
        for roots in product(range(3), repeat=4):
            solitary = any(roots.count(i) == 1 and not mask >> i & 1 for i in range(3))
            for axes in product(range(3), repeat=4):
                raw = sum(prod(g[r][a] for r, a in zip(roots, axes)) for g in steps)
                # Product of the three nontrivial characters of the Klein group.
                char = [0, 0, 0]
                for r, a in zip(roots, axes):
                    if not mask >> r & 1:
                        char[r] ^= a+1
                check(raw == (0 if any(char) else len(steps)))
                if solitary:
                    check(raw == 0)
                total += 1
                removed += solitary
                kept += raw != 0
    return total, removed, kept


def overlap():
    # Three levels and a point in every one of the 81^2 bottom cells.
    # A root number is the concatenation of four ternary digits per level.
    trials = mixed = 0
    for size in (1, 2, 3, 7, 9, 16, 31, 81, 217, 4096, 6561):
        for rep in range(5):
            scopes = ((0, 81**2), (1, 81), (2, 1))
            # A permutation of the original fine vertices.
            keep = {(n* (2 + 9*rep) + rep) % 6561 for n in range(size)}
            check(len(keep) == size)
            data = [{x*(81**k): (3 + k + rep*x + 7*x) % 13
                     for x in range(n) if x*81**k in keep} for k, n in scopes]
            # Exact all-site summation vs contraction over parents.
            fine = [0]*6561
            for k, w in enumerate(data):
                for x, val in w.items():
                    for j in range(x, x + 81**k):
                        fine[j] += val*9**(2-k)
            result = Q(sum(t*t for t in fine), 81**2)
            diagonal = sum(x*x for v in data for x in v.values())
            cross = Q(0)
            for i in range(3):
                for j in range(i+1, 3):
                    p = 81**j
                    dot = sum(v*data[j].get(x//p*p, 0) for x, v in data[i].items())
                    top = min(size, 81**(j-i))
                    check(dot**2 <= top * sum(t*t for t in data[i].values())
                          * sum(t*t for t in data[j].values()))
                    cross += Q(dot, 9**(j-i))
                    mixed += 1
            check(result == diagonal + 2*cross)
            if size == 1:
                check(4*result <= 5*diagonal)
            trials += 1
    return trials, mixed


def growth():
    total = 0
    for b in range(1, 65):
        D = 3**b
        square = sum(Q((D//3**k)**4 * (3**k)**4, b * D**4) for k in range(b))
        # Absolute connector cost if its scalar modulus is one.
        cost = sum(Q(D**4, b * D**4) for _ in product(range(b), repeat=2))
        check(square == 1 and cost == b)
        total += b*b
    return total


if __name__ == "__main__":
    print("PASS rotations, solitary, kept", *rotations(), "grids, cross terms",
          *overlap(), "width pairs", growth())
