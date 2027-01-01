"""Rational checks of the pure mass calibration and four-slot reading."""
from fractions import Fraction as F
from itertools import product
from math import prod

I = ((1, 0), (0, 1))


def scale(c, a):
    return tuple(tuple(c * t for t in row) for row in a)


def mul(a, b):
    return tuple(tuple(sum(x * y for x, y in zip(r, s)) for s in zip(*b))
                 for r in a)


def inv(m):
    (a, b), (c, d) = m
    return scale(F(1, a * d - b * c), ((d, -b), (-c, a)))


def check(history, units, a0):
    matrices = []
    factors = []
    transport = I
    for s, L in enumerate(history):
        diagonal = F(units[s], units[s + 1]) ** 2 + F(1, 5 * L)
        off = F((-1)**s, 10 * L)
        b = ((diagonal, off), (off, diagonal))
        matrices.append(scale(F(1, L**3), b))
        factors.append(diagonal + off)
        transport = mul(transport, scale(1 / factors[-1], b))
        assert mul(transport, ((1,), (1,))) == ((1,), (1,))
    a = a0 / prod(history)
    z = a0**3 / units[-1]**2 / prod(factors)
    assert z == a0**3 / units[0]**2 / prod(
        f * F(units[j + 1], units[j])**2 for j, f in enumerate(factors))
    read = transport
    for s, L in enumerate(history):
        read = mul(inv(matrices[s]), read)
        tail = I
        for m, l, f in zip(matrices[s+1:], history[s+1:], factors[s+1:]):
            tail = mul(tail, scale(l**3 / f, m))
        prefix = prod(history[:s+1])
        assert scale(a0**4 / prefix**4, read) == scale(
            a0**4 / prefix / prod(factors[:s+1]), tail)
    assert scale(a**4 / units[-1]**2, read) == scale(z * a, I)
    return a, z, read


a1, z1, r1 = check([27]*5, [2]*6, F(1, 3))
a2, z2, r2 = check([27, 81, 729], [1, 2, 4, 4], F(1, 27))
assert a1 == a2 and z1 != z2
assert scale(F(1, 4), r1) == scale(z1 / z2 / 16, r2)


def tau(m):
    return m[0][0] + m[1][1]


def rank_one(x, y):
    return ((x*x, x*y), (x*y, y*y))


for a, b, c, d in product(map(F, range(-3, 4)), repeat=4):
    f, g = rank_one(a, b), rank_one(c, d)
    assert tau(f)*tau(g) - tau(mul(f, g)) == (a*d - b*c)**2
    # Include four independent real components of a quaternion.
    norm = a*a + b*b + c*c + d*d
    u, v = a*a, b*b
    h, k = norm, F(1)
    assert (u+v)*(h+k) - u*h - v*k == v*h + u*k >= 0
print("Pure mass histories, tail matrices, normalization and saturation passed")
