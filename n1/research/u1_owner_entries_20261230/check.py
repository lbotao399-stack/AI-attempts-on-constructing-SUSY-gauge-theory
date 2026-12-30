"""Exact checks of the table in section 2 and of the tail decomposition (4), (6).  python3 -I check.py"""
from fractions import Fraction as F
from random import Random

R = Random(20261230)
rat = lambda n=9: F(R.randint(-n, n), R.randint(1, n))
dot = lambda a, b: sum(x * y for x, y in zip(a, b))


def coarse(c, bc, t, r, k, e1, m):
    """(3) with e0 = s k, s*s = c; s is rational here."""
    s = c
    c = s * s
    clamp = min(F(1), t / r)
    e0 = [s * x for x in k]
    price = c * r * r / 2 if r <= t else bc * t * r
    u, v = (e0, e1), ([clamp * x for x in e0], [m * x for x in e1])
    vu, vv = sum(map(dot, v, u)), sum(map(dot, v, v))
    total = vu - vv / 2 - price - F(m) * dot(e1, e1) / 2
    cf0 = dot(v[0], u[0]) - dot(v[0], v[0]) / 2 - price
    cf1 = dot(v[1], u[1]) - dot(v[1], v[1]) / 2
    return total, cf0, cf1, c * (dot(k, k) - r * r) / 2, dot(e1, e1) / 2


n = dict(good=0, bad=0, excess=0)
for _ in range(4000):
    t, r = F(R.randint(1, 9), 10), F(R.randint(1, 20), 10)
    s, bc, m = F(R.randint(1, 9), 5), F(R.randint(1, 9), 40), R.randint(0, 1)
    k, e1 = [rat() for _ in range(3)], [rat() for _ in range(3)]
    total, cf0, cf1, good0, half = coarse(s, bc, t, r, k, e1, m)
    second = 0 if m else cf1                      # m = 1 in G, m = 0 in B_f
    assert m or cf1 == 0
    if r <= t:
        assert cf0 == good0 and total == good0 + second
        n["good"] += 1
    else:
        assert total == cf0 + second
        n["bad"] += 1
        if m:                                     # by plaquettes: too large by |e1|^2/2
            assert cf0 + cf1 - total == half
            n["excess"] += half > 0

for _ in range(300):
    paths = [(rat(), R.randint(0, 9), [rat() for _ in range(3)]) for _ in range(7)]  # c, length, transported k
    cut = R.randint(0, 9)
    vec = lambda P: [sum((c * x[i] for c, _, x in P), F(0)) for i in range(3)]
    full, short = vec(paths), vec([p for p in paths if p[1] <= cut])
    tail = (dot(full, full) - dot(short, short)) / 2
    labels = sum((c * d * dot(x, z) / 2 for c, a, x in paths for d, b, z in paths if max(a, b) > cut), F(0))
    assert tail == labels
print("PASS", n, "300 tail decompositions")
