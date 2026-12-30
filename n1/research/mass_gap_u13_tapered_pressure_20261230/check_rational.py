"""Exact matrix, pressure and summation checks, using only rational operations."""
from collections import Counter
from fractions import Fraction as F
from math import prod
from random import Random

stats = Counter()
rng = Random(3052030)


def check(tag, ok):
    if not ok:
        raise ArithmeticError(tag)
    stats[tag] += 1


def diag(x):
    return [[z if i == j else F(0) for j in range(len(x))] for i, z in enumerate(x)]


def tr(a):
    return list(map(list, zip(*a)))


def mul(a, b):
    return [[sum(u*v for u, v in zip(x, y)) for y in zip(*b)] for x in a]


def add(a, b, t=1):
    return [[u+t*v for u, v in zip(x, y)] for x, y in zip(a, b)]


def gram(a):
    return mul(tr(a), a)


def energy(a):
    return sum(t*t for x in a for t in x)


def elimination(a, b):
    """Works on a copy. Return determinant and, when nonsingular, the solution."""
    k = len(a)
    x = [u+v for u, v in zip(a, b)]
    d = F(1)
    for i in range(k):
        j = next((j for j in range(i, k) if x[j][i]), None)
        if j is None:
            return F(0), None
        if i != j:
            x[i], x[j] = x[j], x[i]
            d = -d
        v = x[i][i]
        d *= v
        x[i] = [u/v for u in x[i]]
        for j in range(k):
            if i != j:
                x[j] = [y-x[j][i]*z for y, z in zip(x[j], x[i])]
    return d, [row[k:] for row in x]


def det(a):
    return elimination(a, [[] for _ in a])[0]


def circle(I):
    """Apply up to three rational reflections, including identity and zero."""
    k = len(I)
    Q = diag([F(rng.choice([-1, 1])) for _ in I])
    for _ in range(rng.randrange(4)):
        x = [F(rng.randrange(-3, 4)) for _ in I]
        if any(x):
            Q = mul(add(I, [[u*v for v in x] for u in x], -2/sum(u*u for u in x)), Q)
    check("orthogonal", gram(Q) == I)
    return [[u/2 for u in row] for row in add(I, Q)]


def test(k, sample):
    I = diag([F(1)]*k)
    O = circle(I)
    start = circle(I) if sample % 7 else I
    if sample % 13 == 0:
        start = O
    check("circle", add(tr(O), O) == add(gram(O), gram(O)))
    s = [F(rng.randrange(1, 5), 4) if sample % 3 else F(1) for _ in I]
    f = [F(rng.randrange(1, 6), 5) for _ in I]
    R, H = diag([x*x for x in s]), diag([x*x for x in f])
    L = diag([x*y for x, y in zip(s, f)])
    K = diag([x/y for x, y in zip(s, f)])
    B = diag([y/x for x, y in zip(s, f)])
    a = [1-x*x for x in s]
    b = [x+(1-x)*y*y for x, y in zip(a, f)]
    Y = mul(mul(K, add(O, start, -1)), K)
    check("displacement", mul(R, add(O, start, -1)) == mul(mul(L, Y), B))
    check("advance", add(R, mul(L, L), -1) == diag([1-x for x in b]))
    N = add(I, mul(add(R, mul(L, L), -1), O), -1)
    M = add(I, mul(R, start), -1)
    D, W = elimination(N, L)
    check("raised", D != 0 and mul(N, W) == L)
    V = mul(O, W)
    Z = mul(L, V)
    T = add(I, Z, -1)
    check("split", add(add(gram(T), gram(Z)), mul(tr(V), mul(diag(a), V)), 2) == I)
    P = add(I, mul(Y, H))
    X = add(mul(P, T), mul(Y, Z))
    check("transport", mul(M, W) == mul(L, X))
    check("determinant", det(M) == D*det(X))
    if det(M) == 0:
        stats["singular starts"] += 1
    u = add(P, mul(X, tr(T)), -1)
    v = add(Y, mul(X, tr(Z)), -1)
    z = mul(X, tr(V))
    check("compression", add(add(gram(tr(P)), gram(tr(Y))), gram(tr(X)), -1) ==
          add(add(gram(tr(u)), gram(tr(v))), mul(mul(z, diag(a)), tr(z)), 2))
    trace = sum(x[i] for i, x in enumerate(mul(R, add(O, start, -1))))
    cost = energy(P)+energy(Y)-k
    check("trace", cost == 2*trace+energy(mul(Y, H))+energy(Y))
    check("quadratic", energy(X)-k <= cost <= energy(H)+3*energy(Y))
    check("contraction", abs(det(T)) <= 1)
    # Check both cap directions with slots at and beyond one, and zero floors.
    for _ in range(3):
        r = [F(rng.randrange(1, 7)) for _ in I]
        new = [x*y for x, y in zip(a, r)]
        n = abs(det(add(I, mul(diag([1-t for t in new]), start), -1)))
        check("cap", abs(det(M)) <= n <= prod(r)*abs(det(M)))
        high = [F(rng.randrange(1, 12), 3) for _ in I]
        top = add(I, mul(diag([1-t for t in high]), O), -1)
        bot = add(I, mul(diag([1-1/t for t in high]), add(I, O, -1)), -1)
        check("reciprocal", top == mul(diag(high), bot) and det(top) == prod(high)*det(bot))


def prices():
    for _ in range(800):
        n = rng.randrange(1, 19)
        q, r, B, tau = F(1, 8), F(3), F(rng.randrange(1, 9)), F(1, 5)
        y = F(rng.randrange(17), rng.choice([16, 1024, 65536]))
        old = F(rng.randrange(4), rng.choice([32, 4096]))
        total = F(0)
        for j in range(n):
            A, T = B*q**j, tau/r**j
            w = max(y, old)
            extra = [rng.randrange(17)*w/16 for _ in range(1+2*rng.randrange(4))]
            c = A/max(w, T)**len(extra)
            got = y*c*prod(extra)
            check("actual", got <= A*y)
            if w <= T:
                check("inflated", c*T**(1+len(extra)) <= A*T)
            check("two amplitudes", got <= A/T*(y*y+old*y))
            total += got
        check("geometric", total <= B/tau/(1-q*r)*(y*y+old*y))


if __name__ == "__main__":
    for size in range(1, 6):
        for s in range(65):
            test(size, s)
    prices()
    singular = stats.pop("singular starts", 0)
    check("contact coverage", singular > 0)
    print("PASS", sum(stats.values()), "exact checks", dict(stats))
    print("singular starts", singular)
