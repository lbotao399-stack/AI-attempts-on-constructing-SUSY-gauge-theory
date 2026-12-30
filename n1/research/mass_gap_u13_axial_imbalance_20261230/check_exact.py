"""Exact independent tests of contact signs, golden powers and finite distributions.

Uses only Python integers and rational numbers. The finite-dimensional
blocks are algebraic tests. No gauge probability estimate is assumed.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product

counts = Counter()


def check(tag, proposition):
    if not proposition:
        raise AssertionError(tag)
    counts[tag] += 1


def transpose(a):
    return list(zip(*a))


def mul(a, b):
    return [[sum(x*y for x, y in zip(r, c)) for c in transpose(b)] for r in a]


def sub(a, b):
    return [[x-y for x, y in zip(r, s)] for r, s in zip(a, b)]


def diag(v):
    return [[x if i == k else 0 for i, x in enumerate(v)] for k in range(len(v))]


def pf(a):
    if not a:
        return F(1)
    return sum((-1)**(j+1)*p*pf([[x for l, x in enumerate(row) if l != 0 and l != j]
                                 for k, row in enumerate(a) if k != 0 and k != j])
               for j, p in enumerate(a[0]) if j and p)


def pack(a, b, c, d):
    return [list(i)+list(j) for i, j in zip(a+c, b+d)]


def blocks():
    I = diag([1]*4)
    Z = diag([0]*4)
    C = [[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]]
    check("relative orientation", pf(C) == -1)
    matrices = [
        (diag([0, 0, 1, 1]), lambda a, b: a),
        (diag([1, 1, 0, 0]), lambda a, b: b),
        (Z, lambda a, b: a*b),
        (I, lambda a, b: F(1))]
    for t in (F(1, 11), F(1, 2), F(1), F(3)):
        d, k = t*t/(1+t*t), t/(1+t*t)
        for r, s in ((1, 0), (0, -1), (F(3, 5), F(4, 5))):
            D = [[d, 0, k*r, k*s], [0, d, -k*s, k*r],
                 [-k*r, k*s, d, 0], [-k*s, -k*r, 0, d]]
            matrices.append((D, lambda a, b, d=d: d+(1-d)*a*b))
    for D, rule in matrices:
        check("GW", sub(mul(transpose(D), D), D) == sub(transpose(D), mul(transpose(D), D)))
        check("charge", mul(transpose(D), C) == mul(C, D))
        for a, b in product((F(-3, 4), 0, F(1, 4), F(1, 2), 1, 4, F(7, 3)), repeat=2):
            M = diag([a, a, b, b])
            X, Y = sub(I, diag([a, 0, b, 0])), sub(I, diag([0, a, 0, b]))
            check("split", mul(Y, X) == sub(I, M))
            check("exchange", mul(transpose(X), C) == mul(C, Y))
            A = mul(C, sub(I, mul(mul(X, sub(I, D)), Y)))
            check("skew", A == sub(Z, transpose(A)))
            check("occupied formula", pf(A) == pf(C)*rule(a, b))
            # F is asymmetric across each charge pair. This avoids
            # adjoining square roots and preserves F^T C F = C M exactly.
            T = diag([a, 1, b, 1])
            check("mass matrix", mul(mul(transpose(T), C), T) == mul(C, M))
            H = pack(mul(C, D), transpose(T), sub(Z, T), sub(mul(mul(T, C), transpose(T)), C))
            check("joint border", pf(H) == pf(sub(Z, C))*pf(A))


# Integer pair (a,b) represents a+b*phi. No rounded trigonometry.
def times(x, y):
    a, b = x
    c, d = y
    return a*c+b*d, a*d+b*c+b*d


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def scale(c, x):
    return c*x[0], c*x[1]


def power(k):
    x, y = (1, 0), ((0, 1) if k >= 0 else (-1, 1))
    k = abs(k)
    while k:
        if k % 2:
            x = times(x, y)
        y = times(y, y)
        k //= 2
    return x


def nonnegative(x):
    # twice the value is A+B*sqrt(5)
    A, B = 2*x[0]+x[1], x[1]
    if B >= 0:
        return A >= 0 or 5*B*B >= A*A
    return A >= 0 and A*A >= 5*B*B


def distributions():
    for k in range(-48, 49):
        check("unit", times(power(k), power(-k)) == (1, 0))
    for k in (0, 2, -2):
        # Terms from the two phase rays are both real at these degrees.
        s = 1 if k == 0 else -1
        check("quadratic cancellation",
              add(scale(3, power(k)), power(-2*k)) == (6-2*s, 0))
    check("fourth survives", add(scale(3, power(4)), power(-8)) != (4, 0))
    for levels in ((-12, -4, 0, 4, 8, 16), (-14, -2, 0, 2, 4, 10), (-24, -8, 0, 8, 16, 40)):
        table = {k: [power(k*j//2) for j in levels] for k in (-2, -1, 1, 2)}
        for masses in product(range(3), repeat=len(levels)):
            N = sum(masses)
            if not N:
                continue
            V = sum(j*j*w for j, w in zip(levels, masses))
            p = sum(w for j, w in zip(levels, masses) if j)
            c = sum((1, 0, -1, 0)[(j//2) % 4]*w for j, w in zip(levels, masses))
            check("bounded loss", 0 <= N-c <= 2*p <= V//2)

            def H(k):
                return tuple(sum(w*y[i] for w, y in zip(masses, table[k])) for i in range(2))

            out = (0, 0)
            for k in (1, -1):
                x = H(k)
                v = times(times(x, x), times(x, H(-2*k)))
                check("cubic tangent", nonnegative(add(v, scale(-N**3, x))))
                out = add(out, v)
            # Q = out*c^2/(2*N^6). At large loss c can be zero.
            if c*2 >= N:
                left = scale(c*c, out)
                right = scale(N**3*c*c, add(H(-1), H(1)))
                check("signed product", nonnegative(add(left, scale(-1, right))))
            if all(j % 4 == 0 for j in levels):
                check("period eight", N-c == 2*sum(w for j, w in zip(levels, masses) if j % 8))
    # No inequality relating the loss alone to the second moment.
    for k in (1, 7, 53, 360):
        H = add(power(4*k), power(-4*k))
        check("invisible sectors", nonnegative(add(H, (-3, 0))) and (8*k) % 8 == 0)


if __name__ == "__main__":
    blocks()
    distributions()
    print("PASS", sum(counts.values()), "exact checks", dict(counts))
