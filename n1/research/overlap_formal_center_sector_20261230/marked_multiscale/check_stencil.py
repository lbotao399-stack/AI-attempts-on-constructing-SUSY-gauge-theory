"""Exact admissible local fixtures. No pressure or asymptotic test."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt
import json


# Primitive integer representatives of unit quaternions, divided by their
# positive Euclidean length. In particular q and -q are distinct SU(2) links.
ONE, I, J, K = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
AXES = (I, J, K)
N = 32
V = (N - 1,) * 4
PLANES = tuple(combinations(range(4), 2))
SCALES = (32768, 65536, 98304)


def small(c):
    t = SCALES[c]
    return (t*t-1,) + tuple(2*t*x for x in AXES[c][1:])


def mul(q, p):
    a, b, c, d = q
    e, f, g, h = p
    r = (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
         a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)
    scale = gcd(*r)
    return tuple(x // scale for x in r)


def inv(q):
    return (q[0], -q[1], -q[2], -q[3])


def neg(q):
    return tuple(-x for x in q)


def rotate(g, q):
    return mul(mul(g, q), inv(g))


def length(q):
    n = sum(x*x for x in q)
    d = isqrt(n)
    assert d*d == n and d > 0
    return d


def vector(q):
    d = length(q)
    return tuple(F(x, d) for x in q[1:])


def shift(v, i, s):
    return v[:i] + (v[i]+s,) + v[i+1:]


def period(v):
    return tuple(x % N for x in v)


def sectors():
    # One ordered basis for each plane avoiding the four-AP character.
    seen = set()
    for u, v in combinations(range(1, 16), 2):
        plane = frozenset((u, v, u ^ v))
        if 15 in plane or plane in seen:
            continue
        seen.add(plane)
        deck = tuple(mul(I if (u >> i) & 1 else ONE,
                         J if (v >> i) & 1 else ONE) for i in range(4))
        b = tuple(((u >> i & 1)*(v >> j & 1)) ^ ((v >> i & 1)*(u >> j & 1))
                  for i, j in PLANES)
        yield deck, b


def frame(x, deck):
    g = ONE
    for z, h in zip(x, deck):
        assert z >= 0
        for _ in range(z // N):
            g = mul(g, h)
    return g


def leaves(v, i, j):
    # Four counterclockwise squares rooted at v. Store the positive bond
    # base, axis and traversal orientation, also for inverse hops.
    directions = [(i, 1), (j, 1), (i, -1), (j, -1)]
    for k in range(4):
        x, path = v, []
        for m, s in directions[k:] + directions[:k]:
            y = shift(x, m, s)
            path.append((x if s > 0 else y, m, s))
            x = y
        assert x == v
        yield path


def links(deck, rank):
    # Set the two outer edges of every leaf, leaving radial edges at one.
    # The products q*a and a^-1 in path order need not commute.
    base = {}
    for p, (i, j) in enumerate(PLANES):
        for k, path in enumerate(leaves(V, i, j)):
            c = p % 3
            q = small(c)
            if c >= rank or (p < 3 and k == 3):
                q = ONE
            a = small((c+1) % 3)
            for (x, m, s), u in zip(path[1:3], (mul(q, a), inv(a))):
                key = (period(x), m)
                assert key not in base
                base[key] = rotate(inv(frame(x, deck)), u if s > 0 else inv(u))
    assert len(base) == 48
    # All other independent cover links are one. Deck conjugations preserve
    # the chord, so every corrected face has chord below 4/4096 < 1/960.
    assert all(2-2*F(q[0], length(q)) < F(1, 4096)**2 for q in base.values())
    return base


def face(path, link):
    q = ONE
    for x, m, s in path:
        u = link(x, m)
        q = mul(q, u if s > 0 else inv(u))
    return q


def transpose(a):
    return tuple(zip(*a))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def product(a, b):
    return tuple(tuple(dot(x, y) for y in transpose(b)) for x in a)


def adjoint(g):
    return transpose([vector(rotate(g, q)) for q in AXES])


def columns(faces):
    # Bare g=1. A quaternion axis is -i sigma_i = 2 T_i. The imaginary
    # part Im(U)/4 of (U-U^-1)/8 has T_i coordinates Im(U)/2.
    return transpose([tuple(sum(row)/2 for row in transpose(map(vector, group)))
                      for group in faces])


def det(a):
    return sum(a[0][i]*(a[1][(i+1)%3]*a[2][(i+2)%3] -
                        a[1][(i+2)%3]*a[2][(i+1)%3]) for i in range(3))


def polar(y, rank):
    s = product(y, transpose(y))
    if det(s) == 0:
        assert rank == 2 and any(s[i][i]*s[j][j] > s[i][j]**2
                                 for i, j in combinations(range(3), 2))
        return ((0,)*6,)*3
    # Paired plane lengths are 3/2 and 2 times Im(q), hence the three
    # candidate singular values. Interpolate on their squares. Certify
    # symmetric positivity and H^2 S=I independently of this prediction.
    assert rank == 3
    e = tuple(q[1:] for q in AXES)
    s2 = product(s, s)
    a, b, c = (F(5*t, t*t+1) for t in SCALES)
    slope = (1/b - 1/a) / (b*b-a*a)
    curve = ((1/c - 1/b) / (c*c-b*b) - slope) / (c*c-a*a)
    h = tuple(tuple((u/a + slope*(v-a*a*u)
                     + curve*(w-(a*a+b*b)*v+a*a*b*b*u))
                    for u, v, w in zip(*row)) for row in zip(e, s, s2))
    assert h == transpose(h) and h[0][0] > 0 and det(h) > 0
    assert h[0][0]*h[1][1] > h[0][1]**2
    assert product(product(h, h), s) == e
    p = product(h, y)
    assert product(p, transpose(p)) == e
    return p


def check(deck, b, rank):
    base = links(deck, rank)

    def cover(x, m):
        return rotate(frame(x, deck), base.get((period(x), m), ONE))

    def periodic(x, m):
        y = period(x)
        return mul(base.get((y, m), ONE), deck[m] if y[m] == N-1 else ONE)

    def read(v, link):
        return tuple(tuple(face(path, link) for path in leaves(v, i, j))
                     for i, j in PLANES)

    def correct(raw):
        # At this root only the first leaf in each plane has both wraps.
        return tuple((neg(f[0]) if bit else f[0], *f[1:]) for f, bit in zip(raw, b))

    raw = read(V, periodic)
    full = correct(raw)
    assert full == read(V, cover)
    y = columns(full)
    p = polar(y, rank)
    if rank == 3:
        assert p == tuple(tuple((F(3, 5) if j < 3 else F(4, 5)) if j%3 == i
                                else 0 for j in range(6)) for i in range(3))
        for i, t in enumerate(SCALES):
            assert y[i][i] == F(3*t, t*t + 1) and y[i][i+3] == F(4*t, t*t + 1)
        # Omitting the correction even changes a two-column direction ratio.
        assert any(4*row[i] != 3*row[i+3] for i, row in enumerate(columns(raw)))
    else:
        assert any(any(row) for row in y) and not any(any(row) for row in p)

    # Non-diagonal genuine local gauge transformation at the root.
    g = (3, 4, 0, 0)
    def gauged(x, m):
        u = periodic(x, m)
        if period(x) == V:
            u = mul(g, u)
        if period(shift(x, m, 1)) == V:
            u = mul(u, inv(g))
        return u

    yg = columns(correct(read(V, gauged)))
    assert yg == product(adjoint(g), y)
    assert polar(yg, rank) == product(adjoint(g), p)
    for i, h in enumerate(deck):
        yr = columns(read(shift(V, i, N), cover))
        pr = polar(yr, rank)
        r = adjoint(h)
        assert yr == product(r, y) and pr == product(r, p)
        # The undressed color contraction changes sign on each AP shift.
        # The profile has the other minus. A pair has two such spin signs.
        x = (2, 3, 5)
        xr = tuple(-dot(row, x) for row in r)
        for c, cr in zip(transpose(y)+transpose(p), transpose(yr)+transpose(pr)):
            assert dot(cr, xr) == -dot(c, x)
        for sigma in (1, -1):
            tau = -sigma
            # Coefficient of the ordered monomial X_(1,a) X_(2,b)
            # in the opposite signed site sum after both AP transports.
            for a, col in enumerate(transpose(r)):
                for j, other in enumerate(transpose(r)):
                    assert tau*dot(col, other) == -sigma*int(a == j)


def main():
    labels = set()
    for deck, b in sectors():
        assert b not in labels and any(b)
        labels.add(b)
        for (i, j), bit in zip(PLANES, b):
            q = mul(deck[j], deck[i])
            assert mul(deck[i], deck[j]) == (neg(q) if bit else q)
        assert all(any(rotate(g, c) == c for g in deck) for c in AXES)
        for rank in (2, 3):
            check(deck, b, rank)
    assert len(labels) == 28
    print(json.dumps(dict(side=N, sectors=len(labels), ranks=[2, 3],
                          face_chord_lt="1/1024",
                          corrected_leaves=2*24*len(labels), ap_shifts=2*4*len(labels),
                          changed_direction=len(labels)), sort_keys=True, separators=(',', ':')))


if __name__ == "__main__":
    main()
