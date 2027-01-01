"""Exact checks for rooted-germs §§4 and 6 on signed finite stencils."""
from fractions import Fraction as F
from itertools import product
from math import prod, factorial
from functools import lru_cache

n = 5
states = list(product((0, 1), repeat=n))
p = [F(2 + j, 9) for j in range(n)]
weights = [prod(p[i] if b else 1-p[i] for i, b in enumerate(row))
           for row in states]
assert sum(weights) == 1


def dist(i, j):
    return min((i-j) % n, (j-i) % n)


def link(i, j):
    if dist(i, j) != 1:
        return 0
    return 1 if abs(i-j) == n-1 else -1


# Exact adjoint-test columns on a twisted ring. A tag changes a diagonal.
# At each principal window keep the diagonal of the full row restriction.
@lru_cache(None)
def column(bits, anchor, radius):
    sites = [j for j in range(n) if dist(j, anchor) <= radius]
    mat = [[F(5+bits[i] if i == j else link(i, j)) for j in sites]
           + [F(i == anchor)] for i in sites]
    for k in range(len(sites)):
        mat[k] = [x/mat[k][k] for x in mat[k]]
        for i in range(len(sites)):
            if i != k:
                mat[i] = [x-mat[i][k]*y for x, y in zip(mat[i], mat[k])]
    out = [F(0)] * n
    for j, row in zip(sites, mat):
        out[j] = row[-1]
    return tuple(out)


inverses = 0
nonsym = False
for bits in states:
    full = [column(bits, j, n) for j in range(n)]
    local = [column(bits, j, 1) for j in range(n)]
    for j, u in enumerate(local):
        err = [(5+bits[i])*u[i]+sum(link(i, l)*u[l] for l in range(n))-(i == j)
               for i in range(n)]
        for i in range(n):
            if dist(i, j) <= 1:
                assert not err[i]
            assert u[i]-full[j][i] == sum(full[l][i]*err[l] for l in range(n))
            nonsym |= u[i] != local[i][j]
        for v in range(n):
            other = bits[:v]+(1-bits[v],)+bits[v+1:]
            for radius in (1, n):
                new = column(other, j, radius)
                old = column(bits, j, radius)
                if dist(j, v) <= radius:
                    bridge = column(other, j, radius)[v]
                    # At the center of the window the resolvent difference
                    # uses both factors compressed to the same window.
                    assert new[j]-old[j] == (2*bits[v]-1)*bridge*old[v]
                else:
                    assert new == old
                inverses += 1
assert nonsym


def partitions(labels):
    if not labels:
        yield ()
        return
    for tail in partitions(labels[1:]):
        yield ((labels[0],),)+tail
        for i in range(len(tail)):
            yield tail[:i]+((labels[0],)+tail[i],)+tail[i+1:]


def cumulant(idx, mean):
    return sum((-1)**(len(g)-1)*factorial(len(g)-1)*prod(mean(z) for z in g)
               for g in partitions(idx))


def conditional(f, known):
    totals = {}
    for bits, w, x in zip(states, weights, f):
        key = tuple(bits[i] for i in known)
        a, b = totals.get(key, (0, 0))
        totals[key] = (a+w*x, b+w)
    return tuple(a/b for bits in states
                 for a, b in [totals[tuple(bits[i] for i in known)]])


def meet(centers, radii):
    seen = {0}
    for _ in centers:
        seen.update({j for i in seen for j in range(len(centers))
                     if dist(centers[i], centers[j]) <= radii[i]+radii[j]})
    return len(seen) == len(centers)


values = {}
roots = [0, 2, 4, 1]
for i, center in enumerate(roots):
    raw = tuple(column(bits, center, n)[center] for bits in states)
    values[i, -1] = raw
    known = []
    prev = conditional(raw, known)
    for v in sorted(range(n), key=lambda j: (dist(j, center), j)):
        known.append(v)
        now = conditional(raw, known)
        delta = tuple(x-y for x, y in zip(now, prev))
        osc = max(abs(x-y) for b, x in zip(states, raw) for c, y in zip(states, raw)
                  if b[:v]+b[v+1:] == c[:v]+c[v+1:])
        assert max(map(abs, delta)) <= osc
        assert sum(w*d for w, d in zip(weights, delta)) == 0
        assert conditional(delta, known[:-1]) == (0,)*len(states)
        values[i, v] = delta
        prev = now
    assert prev == raw


@lru_cache(None)
def mean(keys):
    return sum(w*prod(values[k][s] for k in keys) for s, w in enumerate(weights))


zero = total = 0
for m in (2, 3, 4):
    exact = cumulant(tuple((i, -1) for i in range(m)), mean)
    connected = 0
    for tagged in product(range(n), repeat=m):
        radii = [dist(root, tag) for root, tag in zip(roots, tagged)]
        answer = cumulant(tuple(enumerate(tagged)), mean)
        total += 1
        if not meet(roots[:m], radii):
            assert not answer
            zero += 1
        else:
            connected += answer
    assert exact == connected and exact
    if m == 2:
        assert exact  # distinct roots of full inverse really are correlated
assert zero > 0
# An equal-bit law on two disjoint singletons defeats the product argument.
assert not meet([0, 2], [0, 0])
assert cumulant((0, 1), lambda _: F(1, 2)) == F(1, 4)
print(f"Passed {inverses} signed inverse changes, {total} cumulants, "
      f"{zero} disconnections and correlated-prior control")
