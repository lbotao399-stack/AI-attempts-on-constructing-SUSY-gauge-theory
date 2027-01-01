"""Bare lattice Ward contact on the prescribed cubic, in the exterior algebra.

Use 12 independent rows at two sites. The spin entries are Gaussian
integers divided by a common norm. All denominators are cleared in the comparisons.
"""
from itertools import permutations, product


def add(*ps):
    out = {}
    for p in ps:
        for k, v in p.items():
            out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v}


def scale(a, p):
    return {k: a*v for k, v in p.items() if a*v}


def mul(p, q):
    out = {}
    for i, u in p.items():
        for j, v in q.items():
            if i & j:
                continue
            s = sum((i >> (a+1)).bit_count() for a in range(j.bit_length())
                    if j >> a & 1)
            out[i | j] = out.get(i | j, 0) + (-1)**s*u*v
    return {k: v for k, v in out.items() if v}


def parity(p):
    return (-1)**sum(x > y for i, x in enumerate(p) for y in p[i+1:])


eps = [(*p, parity(p)) for p in permutations(range(3))]
spin = range(2)
color = range(3)
identity = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
# An integer numerator of an SO(3) rotation, denominator 3.
rot = ((1, 2, 2), (2, 1, -2), (-2, 2, -1))
frames = tuple(((a, b0), ((-b0[0], b0[1]), (a[0], -a[1])))
               for a, b0 in (((1, 0), (0, 0)), ((0, 1), (0, 0)),
                             ((0, 0), (-1, 0)), ((0, 0), (0, 1)),
                             ((1, 2), (2, 0)), ((2, 2), (-2, 2))))


def spin_sum(frame):
    norm = sum(u*u+v*v for u, v in frame[0])
    for i, j in product(spin, spin):
        dot0 = cross0 = 0
        for col in spin:
            a, b0 = frame[i][col]
            c, d = frame[j][col]
            dot0 += a*c + b0*d
            cross0 += a*d - b0*c
        assert cross0 == 0 and dot0 == norm*(i == j)
        if dot0:
            yield i, j


def variable(start):
    return [[{1 << (start+3*i+j): 1} for j in color] for i in spin]


def matrix(r, a, s):
    return [[add(*(scale(s*r[j][k], a[i][k]) for k in color))
             for j in color] for i in spin]


def combine(x, y, s=1):
    return [[add(x[i][j], scale(s, y[i][j])) for j in color] for i in spin]


def cross(x, y, k):
    return add(*(scale(t, mul(x[i], y[j])) for i, j, a, t in eps if a == k))


def mass(x):
    return add(*(mul(x[0][j], x[1][j]) for j in color))


def b(x, y):
    # Twice the symmetrization of the bracket.
    return [[ [add(cross(x[i], y[j], k), cross(x[j], y[i], k))
               for k in color] for j in spin] for i in spin]


def dot(a, b):
    # On doubled brackets this is 24 times the pairing.
    return add(*(scale(-(-1)**(i+j), mul(a[i][j][k], b[1-i][1-j][k]))
                 for i, j, k in product(spin, spin, color)))


def vary(x, raw, r, seam, direction, frame):
    """Both charge components. Compute 16*24 times the directed-bond contact.

    On a backward edge implement d(R^-1)=-R^-1(dR)R^-1, with Lie
    algebra velocity at the other end. The central difference contributes
    a further direction sign. All variables are scaled by the same 3.
    """
    rt = tuple(zip(*r))
    nearside = matrix(identity, x, 3)
    farside = matrix(identity, raw, 3*seam)
    y = matrix(r, raw, seam)
    # Differentiate the color transport first. Keep twice the symmetric
    # spin bracket. Sum the spin columns by Gaussian integer arithmetic.
    deriv = [[[{} for _ in color] for _ in spin] for _ in spin]
    for row, src in spin_sum(frame):
        if direction == 1:
            force = combine(nearside, y)[src]
            dy = [[cross(force, y[j], k) for k in color] for j in spin]
        else:
            force = combine(farside, matrix(rt, x, 1))[src]
            local = [[cross(force, farside[j], k) for k in color] for j in spin]
            transported = matrix(r, local, -1)
            assert all(v % 3 == 0 for a in transported for t in a for v in t.values())
            dy = [[{u: v//3 for u, v in t.items()} for t in a] for a in transported]
        for j, k in product(spin, color):
            for a, b0 in ((row, j), (j, row)):
                deriv[a][b0][k] = add(deriv[a][b0][k], scale(direction, dy[j][k]))
    # Apply to the third slot of the given cubic with its first two
    # letters on the left. Multiply by two to match doubled brackets.
    return add(*(scale(-2*t*(-1)**(a+b0),
                       mul(mul(nearside[a][i], nearside[b0][j]),
                           deriv[1-a][1-b0][k]))
                 for i, j, k, t in eps for a, b0 in product(spin, spin)))


def check():
    assert sum(s*rot[0][i]*rot[1][j]*rot[2][k] for i, j, k, s in eps) == 27
    x, y = variable(0), variable(6)
    tests = 0
    for seam, r0, frame in product((-1, 1), (identity, rot), frames):
        r = tuple(tuple(3*v for v in row) for row in r0) if r0 == identity else r0
        a, c = matrix(identity, x, 3), matrix(r, y, seam)
        left, right = b(a, a), b(c, c)
        assert dot(left, left) == scale(24, mul(mass(a), mass(a)))
        assert dot(right, right) == scale(24, mul(mass(c), mass(c)))
        forward = vary(x, y, r, seam, 1, frame)
        backward = vary(y, x, tuple(zip(*r)), seam, -1, frame)
        assert forward == dot(left, b(combine(a, c), c))
        assert backward == dot(right, b(combine(c, a), a))
        delta = combine(a, c, -1)
        diff = b(delta, combine(a, c))
        e = b(delta, delta)
        assert not add(scale(2, forward), scale(2, backward),
                       scale(-4, dot(left, left)), scale(-4, dot(right, right)),
                       scale(3, dot(diff, diff)), dot(left, e), dot(right, e))
        tests += 1
    assert vary(x, x, tuple(tuple(3*v for v in row) for row in identity),
                -1, -1, frames[0]) == {}
    print(tests, "two-endpoint Ward polynomials passed on 12 independent rows")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
