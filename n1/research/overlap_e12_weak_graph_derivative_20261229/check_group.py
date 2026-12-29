"""Exact SU(2) path, orientation, endpoint and diagonal tests."""
from fractions import Fraction as Q
from itertools import product


def check(h, *args):
    if not h:
        raise ValueError(args)


def plus(x, y):
    return tuple(a + b for a, b in zip(x, y))


def scale(a, q):
    return tuple(a*b for b in q)


def bar(q):
    a, b, c, d = q
    return a, -b, -c, -d


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def basis(k):
    return tuple(int(i == k) for i in range(4))


ONE = basis(0)
ZERO = scale(0, ONE)
COLORS = (1, 2, 3)
GROUP = (*(scale(s, basis(i)) for s in (-1, 1) for i in range(4)),
         *(scale(Q(1, 2), v) for v in product((-1, 1), repeat=4)))


def gen(k):
    return scale(Q(1, 2), basis(k))


def adj(w, p):
    return mul(mul(w, p), bar(w))


def tangent(w, dw, p):
    return plus(mul(mul(dw, p), bar(w)), mul(mul(w, p), bar(dw)))


def comm(v, p):
    return plus(mul(v, p), scale(-1, mul(p, v)))


def walk(p):
    w, dw = ONE, ZERO
    for u, du in p:
        w, dw = mul(w, u), plus(mul(dw, u), mul(w, du))
    return w, dw


def reverse(p):
    return [(bar(u), scale(-1, mul(mul(bar(u), du), bar(u)))) for u, du in reversed(p)]


def paths():
    # Probe every orientation of each marked use. Include joint repeated uses.
    total = 0
    for k, u in product(COLORS, GROUP):
        for z in GROUP:
            check(mul(u, z) in GROUP, u, z)
        T = gen(k)
        for index in range(4):
            z = GROUP[(index*5+k) % len(GROUP)]
            path = [(u, mul(T, u)), (z, mul(z, T)), (u, mul(T, u)), (bar(z), ZERO)]
            for mask in range(16):
                p = [reverse([v])[0] if mask & (1 << i) else v for i, v in enumerate(path)]
                w, dw = walk(p)
                check(walk(p+reverse(p)) == (ONE, ZERO), k, p)
                check(walk(reverse(p)) == (bar(w), bar(dw)), k, p)
                v = mul(dw, bar(w))
                check(v[0] == 0, v)
                # Independent path expansion in the initial vertex frame.
                x, vel = ONE, ZERO
                for a, b in p:
                    vel = plus(vel, adj(x, mul(b, bar(a))))
                    x = mul(x, a)
                check(vel == v, w, p)
                for j in COLORS:
                    P = basis(j)
                    check(tangent(w, dw, P) == comm(v, adj(w, P)), j, p)
                total += 1
    return total


def endpoints():
    tests = 0
    # A finite spherical moment check. No integration by parts on the finite group.
    for j, r, b in product(COLORS, repeat=3):
        T, p = gen(j), basis(b)
        s = 0
        d = 0
        for w in GROUP:
            val = adj(w, p)
            dx = tangent(w, mul(T, w), p)
            dxx = comm(T, dx)
            check(dxx[r] == (0 if j == r else -val[r]), w)
            s += dx[r]**2
            d += val[r]*dxx[r]
        check(s == -d == (0 if j == r else 8), s, d)
        if j != r:
            # Product of the field-order mixed connector and the fine half contact.
            for root in (1, 3, 9, 27):
                for h in (1, 3, 9, 81):
                    m = Q(h**4, h**2*(3*h)**2)
                    ordinary = Q(-1, 2)*(-m)*d/len(GROUP)
                    removed = ordinary*root**2
                    check(ordinary == Q(-1, 54), ordinary)
                    check(removed == Q(-root**2, 54), removed)
                    tests += 1
    return tests


def diagonal():
    total = 0
    # ell(w) is twice component j. Its derivative at one is 1 along T_j.
    for w, j, n in product(GROUP, COLORS, (1, 2, 17, 10**8)):
        v = mul(gen(j), w)
        first = 2*n*mul(v, bar(w))[j]
        second = 2*n*mul(w, bar(v))[j]
        check(first == n and second == -n, w, j, n)
        total += 1
    return total


if __name__ == "__main__":
    print("PASS", paths(), "signed paths,", endpoints(), "endpoint prices,",
          diagonal(), "repeated products")
