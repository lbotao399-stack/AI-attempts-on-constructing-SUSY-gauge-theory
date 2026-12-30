"""Exact signed transport tests in the i-Pauli colour convention."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import prod

count = 0


def check(ok, key):
    global count
    if not ok:
        raise ArithmeticError(key)
    count += 1


def rows(a):
    return tuple(tuple(row) for row in a)


def transpose(a):
    return tuple(zip(*a))


def scale(t, a):
    return rows(tuple(t*x for x in v) for v in a)


def plus(a, b):
    return rows(tuple(x+y for x, y in zip(v, w, strict=True)) for v, w in zip(a, b, strict=True))


def matmul(a, b):
    bt = transpose(b)
    return rows(tuple(sum(x*y for x, y in zip(r, c, strict=True)) for c in bt) for r in a)


def quaternion(a, b, c, d):
    n = a*a+b*b+c*c+d*d
    return (Q(2*a*a-n, n), Q(2*a*b, n), Q(2*a*c, n), Q(2*a*d, n))


def mul(q, r):
    s, x, y, z = q
    t, u, v, w = r
    return (s*t-x*u-y*v-z*w, s*u+x*t+y*w-z*v, s*v+y*t+z*u-x*w, s*w+z*t+x*v-y*u)


def inv(q):
    return q[0], -q[1], -q[2], -q[3]


one = (1, 0, 0, 0)
eye = tuple(tuple(int(i == j) for j in range(3)) for i in range(3))
e = tuple((0,)+row for row in eye)


@cache
def adj(q):
    return transpose(tuple(mul(mul(q, v), inv(q))[1:] for v in e))


# Real and imaginary parts of q0*I - sum qa*(i sigma_a).
def fundamental(q):
    s, x, y, z = q
    return ((s, -y), (y, s)), ((-z, -x), (-x, z))


def cmul(a, b):
    x, y = a
    u, v = b
    return plus(matmul(x, u), scale(-1, matmul(y, v))), plus(matmul(x, v), matmul(y, u))


def by_trace(q):
    basis = [fundamental(inv(v)) for v in e]
    u, v = fundamental(q), fundamental(inv(q))

    def entry(a, b):
        re, im = cmul(cmul(a, u), cmul(b, v))
        check(im[0][0] + im[1][1] == 0, "real trace")
        return -(re[0][0] + re[1][1])*Q(1, 2)

    return rows(tuple(entry(a, b) for b in basis) for a in basis)


pool = tuple(quaternion(1+x % 3, (x*x+1) % 7-3, 2-x % 5, 1+x % 4) for x in range(37))


def group_checks():
    for q in pool:
        check(mul(q, inv(q)) == one, "SU(2)")
        check(by_trace(q) == adj(q), "adjoint trace")
        check(matmul(adj(q), transpose(adj(q))) == eye, "unitarity")
        check(adj(tuple(-x for x in q)) == adj(q), "centre")
        for r in pool:
            check(fundamental(mul(q, r)) == cmul(fundamental(q), fundamental(r)), "Pauli")
            check(adj(mul(q, r)) == matmul(adj(q), adj(r)), "representation")


def step(n, x, j, d):
    return tuple((a + (d if i == j else 0)) % n for i, a in enumerate(x))


def route(n, x, y, seed):
    result = []

    def move(j, d):
        nonlocal x
        z = step(n, x, j, d)
        result.append((x if d > 0 else z, j, d < 0))
        x = z

    # Include backward steps, one periodic winding and a contractible loop.
    if seed % 3 == 0:
        for _ in range(n):
            move(seed % 4, -1)
    if seed % 2:
        a, b = seed % 4, (seed+1) % 4
        for j, d in ((a, 1), (b, -1), (a, -1), (b, 1)):
            move(j, d)
    for k in range(4):
        j = (k+seed) % 4
        d = 1 if (seed+k) % 2 else -1
        for _ in range((d*(y[j]-x[j])) % n):
            move(j, d)
    check(x == y, "end point")
    return tuple(result)


def reverse(p):
    return tuple((x, j, not b) for x, j, b in reversed(p))


def evaluate(n, p, U):
    q, sign = one, 1
    for x, j, rev in p:
        a = U(x, j)
        if x[j]+1 == n:
            sign *= -1
        q = mul(q, inv(a) if rev else a)
    return scale(sign, adj(q))


def flatten(B):
    return rows(tuple(x for block in row for x in block[i]) for row in B for i in range(3))


def diagonal(sites, g):
    return flatten([[adj(g(x)) if i == j else scale(0, eye) for j in range(len(sites))]
                    for i, x in enumerate(sites)])


def product_test(n, seed):
    def number(x):
        return sum((n**i)*a for i, a in enumerate(x))

    @cache
    def g(x):
        return pool[(7*number(x)+3*seed+5) % len(pool)]

    @cache
    def U(x, j):
        return pool[(number(x)+11*j+seed) % len(pool)]

    @cache
    def rotated(x, j):
        return mul(mul(g(x), U(x, j)), inv(g(step(n, x, j, 1))))

    zero = (0, 0, 0, 0)
    for j in range(4):
        line = tuple((step(n, zero, j, k), j, False) for k in range(n))
        for p in (line, reverse(line)):
            check(evaluate(n, p, lambda x, i: one) == scale(-1, eye), ("AP winding", j))
            check(evaluate(n, p+reverse(p), U) == eye, ("backtracking", j))
    sites = list(product(range(n), repeat=4))
    levels = [[sites[(11*i+7*k+seed) % len(sites)] for i in range(k)] for k in (2, 3, 5, 6)]
    changing = [diagonal(level, g) for level in levels]
    all_stages = []
    failed_swaps = 0
    for l in range(len(levels)-1):
        xs, ys = levels[l:l+2]
        original, changed = [], []
        for i, x in enumerate(xs):
            row, row2 = [], []
            for j, y in enumerate(ys):
                blocks = []
                for b in range(2):
                    p = route(n, x, y, 3*i+5*j+7*b+seed)
                    c = evaluate(n, p, U)
                    d = evaluate(n, p, rotated)
                    check(evaluate(n, reverse(p), U) == transpose(c), "inverse")
                    check(matmul(c, transpose(c)) == eye, "route unitarity")
                    check(matmul(d, adj(g(y))) == matmul(adj(g(x)), c), "endpoint gauge")
                    failed_swaps += matmul(d, adj(g(x))) != matmul(adj(g(y)), c)
                    k = len(p)//2
                    check(matmul(evaluate(n, p[:k], U), evaluate(n, p[k:], U)) == c, "join")
                    blocks.append((c, d))
                α = Q((1+2*i+3*j+seed) % 5, 4)
                wave = Q(5+l, 5)
                a, b = (scale(wave, plus(scale(α, u), scale(1-α, v)))
                        for u, v in zip(*blocks, strict=True))
                row.append(a)
                row2.append(b)
            original.append(row)
            changed.append(row2)
        A, D = flatten(original), flatten(changed)
        check(matmul(D, changing[l+1]) == matmul(changing[l], A), "one stencil")
        all_stages.append((A, D))
    check(failed_swaps > 0, "swapped endpoint control")
    (A, D), (B, F), (C, G) = all_stages
    X = matmul(A, matmul(B, C))
    Y = matmul(matmul(D, F), G)
    check(X == matmul(matmul(A, B), C), "chain")
    check(matmul(Y, changing[-1]) == matmul(changing[0], X), "chain covariance")

    # Rows are split into four spins and real/imaginary parts.
    # Deliberately omit the relative sign and conjugation in a negative control.
    def wrong_mate(u):
        return rows(u[i ^ 2] for i in range(8))

    # In the order Re0,Im0,Re1,Im1,... the signs from right multiplication
    # by J are -,+ on the two spin components in each chiral pair.
    def mate(u):
        return rows(tuple((1 if i & 2 else -1) * (-a if i & 1 else a) for a in u[i ^ 2])
                    for i in range(8))

    def chir(u):
        return rows(tuple(a if i < 4 else -a for a in row) for i, row in enumerate(u))

    wrong = 0
    for h in range(3):
        u = rows(tuple(Q(((i+1)*j+3*h+i+seed) % 11-5, i+2) for j in range(len(X)))
                 for i in range(8))
        check(mate(mate(u)) == scale(-1, u), "J squared")
        wrong += wrong_mate(wrong_mate(u)) != scale(-1, u)
        check(chir(matmul(u, X)) == matmul(chir(u), X), "chiral")
        check(mate(matmul(u, X)) == matmul(mate(u), X), "paired")
        check(matmul(matmul(u, transpose(changing[0])), Y) ==
              matmul(matmul(u, X), transpose(changing[-1])), "pullback")
    check(wrong == 3, "wrong partner control")


if __name__ == "__main__":
    check(len(set(pool)) > 25, "distinct frames")
    group_checks()
    for n, s in ((2, 1), (3, 3), (4, 2), (5, 7)):
        product_test(n, s)
    print("PASS", count, "exact Pauli, AP, frame, chirality and transport checks")
