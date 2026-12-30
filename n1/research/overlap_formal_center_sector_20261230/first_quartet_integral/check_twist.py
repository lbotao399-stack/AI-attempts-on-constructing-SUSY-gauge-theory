"""Exact projected-column and equal-height grouping checks for twist.md."""
from collections import defaultdict
from itertools import product
from random import Random

rnd = Random(1655333)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def add(a, b):
    return tuple(x+y for x, y in zip(a, b, strict=True))


def scale(x, a):
    return tuple(x*y for y in a)


def signed(a, signs):
    v = (0,)*len(a[0])
    for col, e in zip(a, signs, strict=True):
        v = add(v, scale(e, col))
    return v


def paired(groups, qnorms):
    n = len(groups)
    l2 = sum(qnorms)**2
    # Coefficients of the unordered height lists of the projected Gram square.
    labels = defaultdict(int)
    for i, v in enumerate(groups):
        assert dot(v, v) == qnorms[i]**2
        for j, w in enumerate(groups):
            labels[tuple(sorted((i, j)))] += dot(v, w)
    variation = sum(abs(x) for x in labels.values())
    largest = 0
    for signs in product((-1, 1), repeat=n):
        val = sum(a * signs[i]*signs[j] for (i, j), a in labels.items())
        u = signed(groups, signs)
        assert val == dot(u, u) >= 0
        largest = max(largest, val)
    assert largest <= variation <= l2 <= 16*largest
    u = signed(groups, [1]*n)
    return dot(u, u), variation, largest, l2


def pythagorean(d):
    # Integer vector with prescribed exact length, by stereographic projection.
    z = [rnd.randint(-3, 3) for _ in range(d-1)]
    q = dot(z, z)
    v = (1-q,) + tuple(2*x for x in z)
    return v, 1+q


def maxsq(vs):
    best = 0
    for signs in product((-1, 1), repeat=len(vs)):
        v = signed(vs, signs)
        best = max(best, dot(v, v))
    return best


def unpaired(d, n):
    a, b = [[pythagorean(d)[0] for _ in range(n)] for _ in range(2)]
    # A component of the projected two-column area after a row restriction.
    i, j = sorted(rnd.sample(range(d), 2))
    labels = defaultdict(int)
    for t, v in enumerate(a):
        for u, w in enumerate(b):
            labels[tuple(sorted((t, u)))] += v[i]*w[j]-v[j]*w[i]
    variation = sum(abs(x) for x in labels.values())
    assert 2*variation <= d*d*(maxsq(a)+maxsq(b))


def run():
    # Exact cancellation with unequal heights and paired opposite assignments.
    e = (1, 0, 0, 0)
    assert paired([e, scale(-1, e)], (1, 1)) == (0, 4, 4, 4)
    count = repeats = 0
    for n in range(1, 9):
        for _ in range(8):
            grouped = []
            lengths = []
            for i in range(n):
                v, norm = pythagorean(4)
                # Distinct mixed lines at the same height share a single sign.
                w = tuple(rnd.randint(-5, 5) for _ in range(4))
                raw = [w, add(v, scale(-1, w))]
                grouped.append(signed(raw, [1, 1]))
                lengths.append(norm)
                repeats += 1
            paired(grouped, lengths)
            unpaired(rnd.choice((4, 8, 12, 16)), n)
            count += 1
    # Many heights, four mutually orthogonal real directions, exact maxima.
    vs = [tuple(int(i % 4 == j)*(-1)**(i//4) for j in range(4))
          for i in range(160)]
    assert not any(signed(vs, [1]*len(vs)))
    best = signed(vs, [(-1)**(i//4) for i in range(len(vs))])
    assert dot(best, best) == 4*40**2
    assert len(vs)**2 == 4*dot(best, best)
    print(f"Projected paired cases {count}, two-column cases {count}")
    print(f"Repeated-height groups {repeats}, cancellation cases 2")


if __name__ == "__main__":
    run()
