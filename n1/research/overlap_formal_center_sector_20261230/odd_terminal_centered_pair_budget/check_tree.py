"""Exact finite diagnostics for the raw-tree dispersion inequality.

For the four-box law p on Z^4, use all 24 orders, each with mass p(r)/24.
Restrict to the centered cell. For any comparison vector b, let D be the
sum of the squared sample deviations from b with these unnormalized weights.
For each tree edge take the six orders ending in its axis. Incidence <= 2
gives 6 sum_edges discrepancy^2 <= 4 sum_samples deviation^2. Thus
16 L^4 D >= (23/48)^4 sum_edges discrepancy^2.

The raw internal links are deliberately hard. Test the actual two plateaus
of the compatible clip in a root-fixed raw tree gauge. Coarse links probe
replica dependence, without simulating a repaired field or a gauge law.
The central samples give a lower bound at the full row mean. These finite
fixtures do not estimate probabilities, fitted waves or asymptotic rates.
"""

import json
from collections import Counter
from itertools import pairwise, permutations, product
from math import prod


def box_counts(side):
    # Counts indexed from -4h. Four independent centered 1D draws.
    a = [1]
    for _ in range(4):
        total = 0
        b = []
        for j in range(len(a)+side-1):
            if j < len(a):
                total += a[j]
            if j >= side:
                total -= a[j-side]
            b.append(total)
        a = b
    assert sum(a) == side**4 and a == a[::-1]
    assert all(sum(a[j::side]) == side**3 for j in range(side))
    h = side//2
    center = a[3*h:5*h+1]
    assert 48*min(center) == 48*center[-1] == 23*side**3+60*h*h+62*h+25
    assert 48**4 * center[h]**4 >= 23**4 * side**12
    return center


# Hurwitz units stored as twice their quaternions. Adjoint actions are
# signed permutations on the three real colors. Multiplication is exact.
I = (2, 0, 0, 0)
UNITS = tuple(q for q in product(range(-2, 3), repeat=4)
              if sum(v*v for v in q) == 4 and abs(q[0]) < 2)


def mul(q, p):
    a, b, c, d = q
    w, x, y, z = p
    t = (a*w-b*x-c*y-d*z, b*w+a*x-d*y+c*z,
         c*w+d*x+a*y-b*z, d*w-c*x+b*y+a*z)
    assert all(k % 2 == 0 for k in t)
    return tuple(k//2 for k in t)


def inv(q):
    a, b, c, d = q
    return a, -b, -c, -d


def act(q, sign, v):
    t = mul(mul(q, (0, *(2*k for k in v))), inv(q))
    assert t[0] == 0 and all(k % 2 == 0 for k in t)
    return tuple(sign*k//2 for k in t[1:])


L, N = 3, 32*3**4
O = (0,)*4
CELL = tuple(product((-1, 0, 1), repeat=4))
ORDERS = tuple(permutations(range(4)))


def key(x):
    return sum((7*i+3)*(k % N+5)**2 for i, k in enumerate(x))


def raw(x, y):
    if x > y:
        return inv(raw(y, x))
    axis = next(i for i in range(4) if x[i] != y[i])
    return UNITS[(key(x)+3*key(y)+axis) % len(UNITS)]


def clip(gx, gy, u, replica):
    fixed = mul(mul(gx, u), inv(gy))
    # Squared chord divided by d0^2, d0 = 3^(-300).
    t = (2-mul(fixed, inv(replica))[0])*3**600
    assert t <= 1 or t >= 4
    return mul(mul(inv(gx), fixed if t <= 1 else replica), gy)


def path(r, order):
    x = [0]*4
    yield O
    for i in order:
        while x[i] != r[i]:
            x[i] += 1 if x[i] < r[i] else -1
            yield tuple(x)


def long_prefixes():
    # Test nontrivial common runs along the final axis in cells of side 9.
    tests = 0
    for order, t in product(ORDERS, range(-4, 4)):
        i = order[-1]
        x = tuple(t if j == i else (-1)**j*(j+1) for j in range(4))
        y = x[:i]+(t+1,)+x[i+1:]
        a, b = sorted((tuple(path(x, order)), tuple(path(y, order))), key=len)
        assert a == b[:-1] and {a[-1], b[-1]} == {x, y}
        tests += 1
    return tests


def forest(detour):
    # One root cell. The second tree deliberately contains a detour.
    parent = {}
    for x in CELL:
        if x != O:
            i = next(k for k, t in enumerate(x) if t)
            parent[x] = x[:i]+(0,)+x[i+1:]
    if detour:
        parent[1, 0, 0, 0] = (1, 1, 0, 0)
    frame = {O: I}
    for x in parent:
        v, chain = x, []
        while v != O:
            chain.append(v)
            v = parent[v]
            assert len(chain) <= 4*L
        for y in reversed(chain):
            frame[y] = mul(frame[parent[y]], raw(parent[y], y))
    links = {}
    for x, y in product(CELL, repeat=2):
        if x < y and sum(abs(a-b) for a, b in zip(x, y)) == 1:
            links[x, y] = clip(frame[x], frame[y], raw(x, y), I)
            links[y, x] = inv(links[x, y])
    assert all(links[x, y] == raw(x, y) for x, y in parent.items())
    assert any(q != raw(x, y) for (x, y), q in links.items())
    # Across the positive face the neighbor root is at (3,0,0,0).
    x, y = (1, 0, 0, 0), (2, 0, 0, 0)
    gy = raw((3, 0, 0, 0), y)
    assert len({clip(frame[x], gy, raw(x, y), u)
                for u in (I, (0, 2, 0, 0), (1, -1, 1, 1))}) == 3
    return parent, links


def dist2(v, w):
    return sum((a-b)**2 for a, b in zip(v, w))


def check(detour, shift):
    parent, links = forest(detour)
    counts = box_counts(L)
    v = {x: (i+1, 2*i-1, 7-i) for i, x in enumerate(CELL)}
    deck = (1, -2, 3, -1)

    def lift(x):
        return tuple(a+N*b for a, b in zip(x, deck))

    def ap(x, y):
        winding = sum((b+shift)//N-(a+shift)//N for a, b in zip(x, y))
        return -1 if winding % 2 else 1

    for x, y in links:
        assert raw(lift(x), lift(y)) == raw(x, y)
        assert ap(lift(x), lift(y)) == ap(x, y)
    samples, paths, weights = {}, {}, {}
    for x, order in product(CELL, ORDERS):
        q, sign = I, 1
        walk = tuple(path(x, order))
        for a, b in pairwise(walk):
            q, sign = mul(q, links[a, b]), sign*ap(a, b)
        assert sign == ap(O, x)
        paths[x, order] = walk
        samples[x, order] = act(q, sign, v[x])
        weights[x, order] = prod(counts[t+1] for t in x)
    assert sum(weights[O, o] for o in ORDERS) == 24*counts[1]**4
    assert all(samples[O, o] == v[O] for o in ORDERS)
    # Common probability denominator 24 L^16.
    assert 48**4*min(weights.values()) >= 23**4*L**12
    incidence = Counter()
    energy = wrong = seams = 0
    for x, y in links:
        if x >= y:
            continue
        for o in ORDERS:
            if x[o[-1]] != y[o[-1]]:
                a, b = sorted((paths[x, o], paths[y, o]), key=len)
                assert a == b[:-1]
                assert dist2(samples[x, o], samples[y, o]) == dist2(
                    v[x], act(links[x, y], ap(x, y), v[y]))
    for x, y in parent.items():
        axis = next(i for i in range(4) if x[i] != y[i])
        defect = dist2(v[x], act(raw(x, y), ap(x, y), v[y]))
        energy += defect
        wrong += dist2(v[x], act(raw(x, y), 1, v[y]))
        seams += ap(x, y) < 0
        for o in ORDERS:
            if o[-1] != axis:
                continue
            assert dist2(samples[x, o], samples[y, o]) == defect
            incidence[x, o] += 1
            incidence[y, o] += 1
    assert (energy != wrong) == (shift == 0)
    assert sum(incidence.values()) == 12*(L**4-1) and max(incidence.values()) <= 2
    # Both an arbitrary comparison vector and the restricted barycenter.
    mass = sum(weights.values())
    mean = tuple(sum(w*samples[k][i] for k, w in weights.items()) for i in range(3))
    for b, d in [((17, -2, 9), 1), (mean, mass)]:
        dev = {k: dist2(tuple(d*a for a in u), b) for k, u in samples.items()}
        assert 6*d*d*energy <= 2*sum(n*dev[k] for k, n in incidence.items())
        assert 2*sum(n*dev[k] for k, n in incidence.items()) <= 4*sum(dev.values())
        assert 16*L**4*48**4*sum(weights[k]*s for k, s in dev.items()) >= (
            23**4*24*L**16*d*d*energy)
    return [energy, seams, max(incidence.values())]


if __name__ == "__main__":
    sides = [*range(3, 102, 2), 243, 729]
    for side in sides:
        box_counts(side)
    obj = {"box_sides": len(sides), "central_samples": len(CELL)*24,
           "energy_seams_incidence": [check(t, s) for t, s in product((0, 1), repeat=2)],
           "long_prefixes": long_prefixes(),
           "scope": "finite raw-tree and four-box identities", "tree_edges": L**4-1}
    print(json.dumps(obj,sort_keys=True,separators=(',',':')))
