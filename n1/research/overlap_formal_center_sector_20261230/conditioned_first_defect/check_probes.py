"""Exact conditional rank checks. No gauge estimate."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, prod


def char(v, x):
    return (-1) ** sum((i & j).bit_count() for i, j in zip(v, x, strict=True))


def dual(v, pairs):
    return tuple((p[0] if v[i//2] & 1 else 0) ^ (p[1] if v[i//2] & 2 else 0)
                 for i, p in enumerate(pairs))


def primal(x, pairs):
    bits = [sum((((m & y).bit_count() % 2) << i) for i, m in enumerate(pair))
            for pair, y in zip(pairs, x, strict=True)]
    return bits[0] ^ bits[1], bits[2] ^ bits[3]


gl = list(permutations(range(1, 4), 2))
inputs = list(product(range(4), repeat=4))
outputs = list(product(range(4), repeat=2))
size = len(inputs)
chosen = gl[0], gl[1], gl[3], gl[-1]
fibers = {h: [] for h in outputs}
for x in inputs:
    h = primal(x, chosen)
    fibers[h].append(x)
    assert all(char(v, h) == char(dual(v, chosen), x) for v in outputs)
assert all(len(f) == 16 for f in fibers.values())

# Ordered disjoint groups from random bins.
for j in (1, 2):
    choices = {}
    d, k = 6, 2
    for perm in permutations(range(d)):
        bins = [perm[i*(d//j):(i+1)*(d//j)] for i in range(j)]
        for blocks in product(*(list(combinations(sorted(b), k)) for b in bins)):
            choices[blocks] = choices.get(blocks, 0) + 1
    assert len(set(choices.values())) == 1
    assert len(choices) == prod(comb(d-i*k, k) for i in range(j))

# Signed tests with p=4/3.
for z in (0, 1):
    a = {x: (1 + sum((i+1)*u for i, u in enumerate(x))) % 5 - 2 + z
         for x in inputs}
    f = {x: y**3 for x, y in a.items()}
    fourier = {u: sum(char(u, x)*f[x] for x in inputs) for u in inputs}
    assert sum(c*c for c in fourier.values()) == size * sum(c*c for c in f.values())
    means = {h: Q(sum(f[x] for x in xs), len(xs)) for h, xs in fibers.items()}
    mean = Q(fourier[(0,)*4], size)
    assert sum((m-mean)**2 for m in means.values()) / 16 == sum(
        Q(fourier[dual(v, chosen)], size)**2 for v in outputs if any(v))
    for v in outputs[1:]:
        s = 2*sum(map(bool, v))
        avg = Q(sum(fourier[dual(v, mats)]**2 for mats in product(gl, repeat=4)),
                len(gl)**4)
        active = [bool(v[i//2]) for i in range(4)]
        restricted = sum(c*c for u, c in fourier.items() if list(map(bool, u)) == active)
        assert avg == Q(restricted, 3**s)
    for masks in product(range(1, 4), repeat=4):
        for s in (1, 2, 3, 4):
            sm = sum(Q(fourier[tuple(m if i in block else 0
                                     for i, m in enumerate(masks))], size)**2
                     for block in combinations(range(4), s))
            assert (sm / 3**s)**2 <= Q(sum(y**4 for y in a.values()), size)**3

print("Probe transforms, bin symmetry and both Walsh estimates passed")

# Connected coefficients with tied floors, zeros and unmatched readings.
points = 0
for event in (0, 1):
    allowed = {x for x in inputs if (x[0] & 1) == event and
               (event or primal(x, chosen) != (0, 0))}
    weight = {x: (1 + (x[2]+x[3]) % 4) * int(x in allowed) for x in inputs}
    total = sum(weight.values())
    assert total > 0
    cuts = {x: (Q(x[0], 4), Q(x[1], 4), Q(x[1], 4), Q(int(x[3] == 0)))
            for x in inputs}
    for piece in range(4):
        mid = Q(2*piece + 1, 8)
        step = Q(1, 16)
        for h, xs in fibers.items():
            local = sum(weight[x] for x in xs)

            def stats(x, u):
                ds = tuple(min(u, z) for z in cuts[x])
                n = sum(z > u for z in cuts[x])
                return sum(ds), sum(y*y for y in ds), n

            def avg(ys, den, u, op):
                return Q(sum(weight[x]*op(*stats(x, u)) for x in ys), den) if den else Q(0)

            def first(u):
                return avg(xs, local, u, lambda d, b, n: d)

            def second(u):
                return (avg(xs, local, u, lambda d, b, n: d*d-b)-first(u)**2)/2

            def test(d, b, n):
                return n

            g = avg(inputs, total, mid, test)
            change = avg(xs, local, mid, test)-g
            assert local*change == sum(weight[x]*stats(x, mid)[2] for x in xs)-g*local
            assert first(mid+step)-first(mid-step) == 2*step*(change+g)
            alpha = first(mid)
            assert second(mid+step)-second(mid-step) == 2*step*avg(
                xs, local, mid, lambda d, b, n: (d-alpha-mid)*n)
            points += 1

print("Exact conditional coefficient sweep cases", points)
