"""Finite exterior checks for iterated-variation.md, in source order."""
from itertools import permutations
from math import factorial

# Three odd equation sources, two odd spectators, four final slots.
OFFSET = 5
ALL = 15 << OFFSET
ONE = {0: 1}


def add(*polys):
    z = {}
    for p in polys:
        for k, v in p.items():
            z[k] = z.get(k, 0) + v
    return {k: v for k, v in z.items() if v}


def scale(c, f):
    return {k: c * v for k, v in f.items() if c * v}


def times(*args):
    z = ONE
    for p in args:
        h = {}
        for k, v in z.items():
            for l, w in p.items():
                if k & l:
                    continue
                inversions = sum((k >> (i + 1)).bit_count()
                                 for i in range(l.bit_length()) if l & (1 << i))
                h[k | l] = h.get(k | l, 0) + (-1)**inversions * v * w
        z = {k: v for k, v in h.items() if v}
    return z


def diff(i, f):
    b = 1 << i
    return {k ^ b: (-1)**((k & (b - 1)).bit_count()) * v
            for k, v in f.items() if k & b}


def exponential(f):
    z = p = ONE
    for j in range(1, 6):
        p = times(p, f)
        assert all(v % factorial(j) == 0 for v in p.values())
        z = add(z, {k: v // factorial(j) for k, v in p.items()})
    assert not p
    return z


a, b, c, y, z, x0, x1, x2, x3 = [{1 << i: 1} for i in range(9)]
U = [a, b, c]
X = [x0, x1, x2, x3]
potential = add(times(x0, x1), scale(2, times(x1, x2)), times(x2, x3),
                scale(-4, times(x0, x1, x2, x3)))
rho = exponential(potential)


def integral(f):
    return {k ^ ALL: v for k, v in times(rho, f).items() if k & ALL == ALL}


def variation(i, f):
    p, q, r = ((i + j) % 4 for j in range(3))
    return add(times(add(ONE, times(X[q], X[r])), diff(OFFSET + p, f)),
               scale(i + 2, times(X[r], diff(OFFSET + q, diff(OFFSET + p, f)))))


def transpose(i):
    # Reconstruct rho R by the complementary-monomial pairing without
    # using the bracket or the formula for the completed variation.
    g = {}
    for j in range(16):
        m = j << OFFSET
        sign = times({m: 1}, {ALL ^ m: 1})[ALL]
        g[m] = sign * integral(variation(i, {ALL ^ m: 1})).get(0, 0)
    return times(exponential(scale(-1, potential)), g)


R = [transpose(i) for i in range(3)]
P = add(*(times(v, r) for v, r in zip(U, R)),
        times(y, x2), times(z, x3), times(y, z, x0, x2),
        times(a, b, x0, x3), times(c, y, x0, x1),
        times(a, y, z, x1), times(a, b, c, x2),
        scale(-2, times(b, z)), times(a, c, y, z))
E = exponential(P)
Einv = exponential(scale(-1, P))


def direct(i, f):
    g = times(E, f)
    return times(Einv, add(diff(i, g), variation(i, g), scale(-1, times(R[i], g))))


def bracket(i, f):
    p, q = OFFSET + i, OFFSET + (i + 1) % 4
    return scale(i + 2, times(X[(i + 2) % 4],
                              add(times(diff(q, P), diff(p, f)),
                                  scale(-1, times(diff(p, P), diff(q, f))))))


def expanded(i, f):
    cross = bracket(i, P)
    assert all(v % 2 == 0 for v in cross.values())
    h = add(diff(i, P), scale(-1, R[i]), variation(i, P),
            {k: v // 2 for k, v in cross.items()})
    return add(diff(i, f), variation(i, f), bracket(i, f), times(h, f))


def check():
    assert times(E, Einv) == ONE
    for i in range(3):
        assert bracket(i, P)
        for j in range(16):
            f = {j << OFFSET: 1}
            assert integral(variation(i, f)) == integral(times(R[i], f))
    seen = 0
    for f in (ONE, x1, times(x2, x3), times(a, z, x0), add(x0, x1)):
        for order in permutations(range(3)):
            g, h = f, integral(times(E, f))
            for i in order:
                expected = direct(i, g)
                g = expanded(i, g)
                assert g == expected
                h = diff(i, h)
                assert integral(times(E, g)) == h
                seen += bool(h)
    assert seen > 15

    def anti(i, j, f):
        return add(expanded(i, expanded(j, f)), expanded(j, expanded(i, f)))
    witness = [anti(i, j, f) for i, j in permutations(range(3), 2)
               for f in (ONE, x0, times(x0, x1))]
    assert any(witness)
    assert not any(integral(times(E, g)) for g in witness)
    print("Iterated source variations: 48 transposes, 90 compositions, 18 curvature tests")


if __name__ == "__main__":
    check()
