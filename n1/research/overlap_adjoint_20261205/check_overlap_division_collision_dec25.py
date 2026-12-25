"""Rational tests of the current, collision and aggregate scalar recursions.

Issue 305, OpenAI Codex GPT-6 /root under Li Botao, 25 December 2026 UTC.
Synthetic transfer matrices test finite identities, not the analytic estimates.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, prod


counts = Counter()


def check(key, value):
    if not value:
        raise AssertionError((key, counts[key]))
    counts[key] += 1


def mul(a, b):
    cols = tuple(zip(*b, strict=True))
    return tuple(tuple(sum(x*y for x, y in zip(row, col, strict=True))
                       for col in cols) for row in a)


def scale(a, c):
    return tuple(tuple(x*c for x in row) for row in a)


def add(*items):
    return tuple(tuple(map(sum, zip(*rows, strict=True)))
                 for rows in zip(*items, strict=True))


def sub(a, b):
    return add(a, scale(b, -1))


def inv(a):
    (w, x), (y, z) = a
    return scale(((z, -x), (-y, w)), Q(1, w*z-x*y))


def recursion(n, steps):
    # n=81 is the actual volume multiplier of one ternary subdivision.
    # First two rows form the lower reading. Row three is its complement.
    eye = ((1, 0), (0, 1))
    old = eye+((0, 0),)
    zero = ((0,), (0,), (0,))
    t = [[((8+s, 1+(i % 3), -1), (2*s-1, 7+i % 2, 1+s),
           (1+i % 4, -1-s, 2)) for i in range(n)] for s in range(steps)]
    u = [None]*steps + [old]
    mat = [None]*steps
    for s in reversed(range(steps)):
        b = scale(add(*(mul(a, u[s+1]) for a in t[s])), Q(1, n))
        mat[s] = b[:2]
        u[s] = mul(b, inv(mat[s]))
        check("normalized constant", u[s][:2] == eye)
    check("noncommuting", mul(mat[0], mat[1]) != mul(mat[1], mat[0]))
    coord = [((7,), (-2,))]
    for s in range(steps):
        coord.append(scale(mul(inv(mat[s]), coord[-1]), Q(1, n)))

    def children(s, o):
        return tuple(range(n*o, n*(o+1)))

    def push(s, o, array):
        return add(*(mul(a, array[i]) for i, a in
                     zip(children(s, o), t[s], strict=True)))

    def run(mode):
        # Test the very same two input arguments on each incoming site.
        def f(i):
            return 1 if not mode else (i*13+1) % 9 - 4

        def g(i):
            return 1 if not mode else (i*i+5*i-1) % 7 - 3

        top = n**steps
        r = [None]*steps + [[scale(old, f(i)) for i in range(top)]]
        p = [None]*steps + [[scale(old, f(i)*g(i)) for i in range(top)]]
        forcing = [None]*steps
        j = [mul(d, coord[-1]) for d in r[-1]]
        for s in reversed(range(steps)):
            # The polarized term includes both diagonal and crossing sites.
            size = n**s
            r[s], p[s], forcing[s] = [], [], []
            for o in range(size):
                d = scale(inv(mat[s]), Q(1, n))
                r[s].append(mul(push(s, o, r[s+1]), d))
                p[s].append(mul(push(s, o, p[s+1]), d))
                check("adjacent smearing", push(s, o, j) == mul(r[s][o], coord[s]))
                span = n**(steps-s)
                group = range(span*o, span*(o+1))
                a = sum(f(i) for i in group)
                b = sum(g(i) for i in group)
                c = sum(f(i)*g(i) for i in group)
                forcing[s].append(((a*b+2*c,), (c-3*a*b,), (a*b-c,)))
                if not mode:
                    check("single constant", r[s][o] == u[s])
                    check("pair constant", p[s][o] == u[s])
            j = [mul(d, coord[s]) for d in r[s]]
        return p, forcing

    lifts, source = zip(*(run(mode) for mode in (0, 1)), strict=True)
    q = [[[zero for _ in range(n**s)] for s in range(steps+1)]
         for _ in range(2)]
    z = [[] for _ in range(steps)]
    for s in reversed(range(steps)):
        for o in range(n**s):
            for mode in range(2):
                raw = add(push(s, o, q[mode][s+1]), source[mode][s][o])
                if mode == 0:
                    z[s].append(raw[:2])
                q[mode][s][o] = sub(raw, mul(lifts[mode][s][o], z[s][o]))
                if mode == 0:
                    check("constant projected", q[0][s][o][:2] == zero[:2])

    v = [[zero[:2]]]
    wrong = 0
    for s in range(steps):
        back = scale(inv(mat[s]), Q(1, n))
        v.append([mul(back, sub(v[s][i//n], z[s][i//n])) for i in range(n**(s+1))])
        # Direct ancestor products with the first removed coordinate on the right.
        for i, expected in enumerate(v[-1]):
            prod_ok = prod_bad = eye
            good = bad = zero[:2]
            ancestor = i
            for j in range(s, -1, -1):
                ancestor //= n
                m = scale(inv(mat[j]), Q(1, n))
                prod_ok, prod_bad = mul(prod_ok, m), mul(m, prod_bad)
                good = sub(good, mul(prod_ok, z[j][ancestor]))
                bad = sub(bad, mul(prod_bad, z[j][ancestor]))
            check("ancestor product", expected == good)
            wrong += bad != expected
    check("order control", wrong > 0)

    for mode in range(2):
        h = [mul(a, b) for a, b in zip(lifts[mode][-1], v[-1], strict=True)]
        full = separate = omitted = 0
        for s in reversed(range(steps)):
            # Include a nonzero linear scalar on the preimage, at every level.
            for i, row in enumerate(h):
                read = ((1+i % 3, -2, 1+s),)
                full += mul(read, row)[0][0]
                val = mul(read, q[mode][s+1][i])[0][0]
                omitted += val
                separate += val+mul(mul(read, lifts[mode][s+1][i]), v[s+1][i])[0][0]
            h = [add(push(s, o, h), source[mode][s][o]) for o in range(n**s)]
            for o, row in enumerate(h):
                check("actual collision", row == add(q[mode][s][o],
                      mul(lifts[mode][s][o], v[s][o])))
        check("scalar retained", full == separate and full != omitted)
        check("terminal collision", h == q[mode][0])

def scalar():
    for k in range(2, 11):
        def orders(left, number):
            if not number:
                yield ()
                return
            for j in range(left+1):
                for tail in orders(left-j, number-1):
                    yield (j,)+tail
        for seed in range(1, 6):
            values = [[Q((seed*j+2*i+j*j) % 11-5, 1+j)**(j+1)
                       for j in range(6)] for i in range(k)]
            coeffs = [Q(1)]
            for row in values:
                out = [Q(0)]*(len(coeffs)+len(row)-1)
                for j, a in enumerate(coeffs):
                    for l, b in enumerate(row):
                        out[j+l] += a*b
                coeffs = out
            local = sum(prod(values[i][j] for i, j in enumerate(js))
                        for js in orders(3, k))
            check("order three", local == sum(coeffs[:4]))
            count = 0
            rest = Q(0)
            for stop in range(k):
                for js in orders(3, stop):
                    degree = 4-sum(js)
                    rest += (prod(values[i][j] for i, j in enumerate(js))
                             *sum(values[stop][degree:])*prod(map(sum, values[stop+1:])))
                    count += 1
            check("branch count", count == comb(k+3, 4))
            check("stopped remainder", rest == sum(coeffs[4:]))
    # A product of separated profiles has no microscopic diagonal contact.
    for n in (3, 9, 27):
        for ix in product(range(n), repeat=2):
            diagonal = sum((i == ix[0])*(i == ix[1]) for i in range(n))
            check("true diagonal", diagonal == int(ix[0] == ix[1]))


def exponents():
    a, g, nu, loss, w = Q(2, 5), Q(1, 25), Q(9, 10), Q(1, 100), Q(1, 20)
    check("single odd", 4-Q(7, 2)-a-loss == Q(9, 100))
    check("single even", 4-3-a-loss == Q(59, 100))
    check("preimage tail", 4-3-2*a-loss-2*g == Q(11, 100))
    check("matching column", -nu+loss+w == -Q(84, 100))
    check("matching complement", Q(1, 2)-2*a-2*g+w == -Q(33, 100))
    check("matching backward", -4+3+loss+2*a+2*g-w == -Q(16, 100))
    check("matching remainder", 1-3*a-g+w == -Q(19, 100))
    check("scalar scaling", 4-4*nu-2*a-g == -Q(11, 25))
    for k in range(3, 257):
        check("degree at least three", 1-k*a <= -Q(1, 5))
    for n in range(1, 225):
        for s in range(n+1):
            check("gauge smallness", (4-a)*s+Q(29, 10)*(n-s)-s*loss
                  == Q(29, 10)*n+Q(69, 100)*s)
            check("scalar root sum", a*s+Q(29, 10)*(n-s) >= a*n)


if __name__ == "__main__":
    recursion(81, 2)
    recursion(3, 5)
    scalar()
    exponents()
    print("PASS", sum(counts.values()), dict(counts))
