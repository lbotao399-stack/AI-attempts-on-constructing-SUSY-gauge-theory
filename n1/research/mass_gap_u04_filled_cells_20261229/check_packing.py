"""Exact signed exterior, packing and extraction checks for the filled-cell price."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import factorial, prod
from random import Random

I2 = (1, 0, 0, 1)
ZERO = (0, 0, 0, 0)


def times(a, b):
    r, s, t, u = a
    v, w, x, y = b
    return (r*v+s*x, r*w+s*y, t*v+u*x, t*w+u*y)


def size(v):
    a, b, c, d = v
    return max(abs(a)+abs(b), abs(c)+abs(d))


def scale(k, v):
    return tuple(k*x for x in v)


def add(a, b):
    return tuple(x+y for x, y in zip(a, b, strict=True))


def check(h):
    if not h:
        raise AssertionError("packing audit failed")
    global checks
    checks += 1


def crossing(a, b, odd):
    # Odd source labels only. The supplied slots need not be scalar.
    return (-1)**sum(((b & odd) & ((1 << j)-1)).bit_count()
                     for j in range(a.bit_length()) if a & odd & (1 << j))


def merge(poly, key, v):
    poly[key] = add(poly.get(key, ZERO), v)


def exponential(entries, k, odd):
    """Ordered powers of the exterior series, with exact exponential divisors."""
    layer = {0: I2}
    out = dict(layer)
    for j in range(1, k+1):
        layer1 = {}
        for a, u in layer.items():
            for b, v in entries:
                if not a & b:
                    merge(layer1, a | b, scale(Q(crossing(a, b, odd), j), times(u, v)))
        layer = layer1
        for a, u in layer.items():
            merge(out, a, u)
    return out


def pack(entries, powers, odd):
    """The regular exponential acts after an ordered disjoint packing."""
    layers = {(0, 0): I2}
    for b, v, support in entries:
        new = dict(layers)
        for (a, seen), u in layers.items():
            if not ((a & b) or (seen & support)):
                merge(new, (a | b, seen | support),
                      scale(crossing(a, b, odd), times(u, v)))
        layers = new
    out = {}
    for (a, _), u in layers.items():
        for b, v in powers.items():
            if not a & b:
                merge(out, a | b, scale(crossing(a, b, odd), times(u, v)))
    return out


def grouped(reg, exc, k, odd):
    """Independent enumeration by chosen subsets, with no DP or label sorting shortcut."""
    masks = {1 << i: i for i in range(k)}
    atoms = reg + [(a, v) for a, v, _ in exc]
    groups = {}
    for j in range(k+1):
        for sub in combinations(range(len(atoms)), j):
            labels = [i for a in sub for bit, i in masks.items() if atoms[a][0] & bit]
            if len(set(labels)) != len(labels):
                continue
            front = [a for a in sub if a >= len(reg)]
            back = [a for a in sub if a < len(reg)]
            flags = [exc[i-len(reg)][2] for i in front]
            if any(a & b for a, b in combinations(flags, 2)):
                continue
            block = ZERO
            for order in permutations(back):
                signed = [i for a in (*front, *order) for bit, i in masks.items()
                          if atoms[a][0] & bit & odd]
                neg = sum(a > b for a, b in combinations(signed, 2)) % 2
                value = I2
                for a in reversed((*front, *order)):
                    value = times(atoms[a][1], value)
                block = add(block, scale(Q((-1)**neg, factorial(len(back))), value))
            check(size(block) <= prod(size(atoms[i][1]) for i in sub))
            merge(groups, sum(1 << b for b in labels), block)
    return groups


def trial(seed):
    rng = Random(seed)
    k = seed % 6 + 1
    odd = rng.randrange(1 << k)
    all_labels = (1 << k)-1

    def matrix():
        return tuple(rng.randrange(-2, 3) for _ in range(4))

    reg = [(1 << j, matrix()) for j in range(k)]
    reg += [(rng.randint(1, all_labels), matrix()) for _ in range(2)]
    exc = [(rng.randint(1, all_labels), matrix(), rng.randint(1, 7)) for _ in range(3)]
    A = pack(exc, exponential(reg, k, odd), odd)
    B = grouped(reg, exc, k, odd)
    for a in range(1 << k):
        check(A.get(a, ZERO) == B.get(a, ZERO))
    for r in (Q(1), Q(1, 2), Q(1, 13)):
        total = sum(r**a.bit_count()*size(t) for a, t in A.items())
        price = prod(1+r**a.bit_count()*size(v) for a, v, *_ in reg + exc)
        check(total <= price)
        check(size(A.get(all_labels, ZERO)) <= price/r**k)
    return size(A.get(all_labels, ZERO)) != 0


def controls():
    X, Y = (0, 1, 0, 0), (0, 0, 1, 0)
    reg = [(1, X), (2, Y)]
    check(exponential(reg, 2, 3)[3] == (Q(1, 2), 0, 0, Q(-1, 2)))
    check(exponential(reg, 2, 0)[3] != exponential(reg, 2, 3)[3])
    check(times(X, Y) != times(Y, X))
    check(3 not in pack([(1, X, 1), (2, Y, 1)], {0: I2}, 3))
    check(3 in pack([(1, X, 1), (2, Y, 2)], {0: I2}, 3))
    check(3 not in exponential([(1, I2), (1, I2)], 2, 3))
    for k in range(8, 21):
        # Omitting the exponential divisor would violate even the elementary subset budget.
        check(factorial(k) > 2**k)


if __name__ == "__main__":
    checks = 0
    controls()
    nonzero = sum(trial(s) for s in range(120))
    check(nonzero > 60)
    print(f"PASS {checks} signed packing and extraction checks, {nonzero} nonzero top words")
