"""Exact Berezin, chiral contact and mass-response controls on eight slots.

Use the exterior basis and a Pfaffian of the complement. In particular,
no massive or massless inverse is used to build an ordered word.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import prod


N = 8
I = tuple(range(N))
F = tuple(range(N//2))
MASKS = range(1 << N)
ODD = (1, -1, 1, -1)
PAIRS = tuple(3 << (2*i) for i in F)
UNIT = tuple(tuple(Q(i == j) for j in I) for i in I)
MASS = (Q(0), Q(1, 701), Q(1, 4), Q(3, 4), Q(1))
CHECKS = 0


def check(value, statement):
    global CHECKS
    if not value:
        raise ValueError(statement)
    CHECKS += 1


def turn(basis, i, j, c, s):
    u, v = basis[i], basis[j]
    basis[i] = tuple(c*x + s*y for x, y in zip(u, v))
    basis[j] = tuple(c*y - s*x for x, y in zip(u, v))


def transpose(a):
    return tuple(zip(*a))


def multiply(a, b):
    t = transpose(b)
    return tuple(tuple(sum(x*y for x, y in zip(u, v)) for v in t) for u in a)


def linear(a, b, t):
    return tuple(tuple(x + t*(y-x) for x, y in zip(u, v)) for u, v in zip(a, b))


J = tuple(tuple(((-1)**i)*Q(j == i ^ 1) for j in I) for i in I)
C = tuple(tuple(-ODD[i//2]*v for v in row) for i, row in enumerate(J))


def examples():
    """A GW circle, a kernel with each possible sign and a repeated height."""
    z, u = (Q(0), Q(1)), (Q(1), Q(0))
    p, q = (Q(3, 5), Q(4, 5)), (Q(5, 13), Q(12, 13))
    for case, (a, b) in enumerate(((z, z), (u, u), (u, z), (p, z), (p, p),
                                   (p, q), (p, u), (z, q), (u, z), (z, u))):
        basis = list(UNIT)
        if case != 0:
            for i in (0, 1, 2, 3):
                turn(basis, i, i+4, p[0], (-1)**(i//2 + case)*p[1])
        turn(basis, 0, 1, *q)
        turn(basis, 6, 7, q[0], -q[1])
        bmat = [[Q(0)]*N for _ in I]
        for start, (c, s) in ((0, a), (4, b)):
            for i in (start, start+1):
                bmat[i][i] = bmat[i+2][i+2] = c*c
                bmat[i][i+2], bmat[i+2][i] = c*s, -c*s
        if case >= 8:
            # Four same-chirality kernel slots. The other four have D=1.
            bmat = [tuple(x*int(i//2 % 2 == case % 2) for x in row)
                    for i, row in enumerate(UNIT)]
        d = multiply(multiply(basis, bmat), transpose(basis))
        expected = (lambda m: m*m) if case >= 8 else (
            lambda m, a=a, b=b: prod(c*c + (s*m)**2 for c, s in (a, b)))
        yield case, d, expected


def raw(A):
    """Top exterior coefficient for the listed basis followed by exp(A)."""
    @lru_cache(maxsize=None)
    def pf(t):
        if not t:
            return Q(1)
        return sum((-1)**(k+1) * A[t[0]][t[k]] * pf(t[1:k]+t[k+1:])
                   for k in range(1, len(t)))

    values = []
    for m in MASKS:
        head = tuple(i for i in I if m & (1 << i))
        rest = tuple(i for i in I if not m & (1 << i))
        cross = sum(i > j for i in head for j in rest)
        values.append((-1)**cross * pf(rest))
    return tuple(values)


def centre(w, sign=1):
    """Right contraction of the later row against the earlier row."""
    for k, mask in enumerate(PAIRS):
        w = tuple(w[m] + sign*ODD[k]*w[m ^ mask] if m & mask == mask else w[m]
                  for m in MASKS)
    return w


def insert(w, t, mask=15):
    """Independent sparse update with each oriented pair in turn."""
    for k, pair in enumerate(PAIRS):
        if (1 << k) & mask:
            w = tuple(w[m] if m & pair else w[m] - t*ODD[k]*w[m | pair] for m in MASKS)
    return w


def complete_coefficient(w, s):
    return prod(-ODD[i] for i in s)*w[sum(PAIRS[i] for i in s)]


def complete_polynomial(w):
    return tuple(sum(complete_coefficient(w, s) for s in combinations(F, k))
                 for k in range(5))


def test():
    negative = set()
    live_zero = set()
    for case, d, expected in examples():
        a = multiply(C, d)
        check(tuple(tuple(-x for x in row) for row in a) == transpose(a), "CD is skew")
        check(linear(d, transpose(d), Q(1, 2)) == multiply(transpose(d), d), "GW")
        w = centre(raw(a))
        coeff = complete_polynomial(w)
        for k in range(5):
            for s in combinations(F, k):
                v = complete_coefficient(w, s)
                check(v >= 0, ("complete sign", case, s))
                if not w[0] and v:
                    live_zero.add((case, s))
        check(sum(coeff) == 1, "packed top")
        check(insert(w, Q(1))[0] == 1, "unit mass")
        check(insert(insert(w, Q(-2, 9)), Q(2, 9)) == w, "inverse shift")
        for t in MASS:
            empty = expected(t)
            y = insert(w, t)
            physical_raw = raw(linear(a, C, t))
            actual = centre(physical_raw)
            check(actual[0] == y[0] == empty, "vacuum with multiplicities")
            check(t**4 <= y[0] <= 1, "physical bounds")
            check(sum(b*t**k for k, b in enumerate(coeff)) == y[0], "polynomial")
            slope = sum(k*coeff[k]*t**(k-1) for k in range(1, 5))
            check(sum(complete_coefficient(y, (i,)) for i in F) == slope,
                  "differentiate at an occupied line")
            check((1-t)*slope == sum(complete_coefficient(actual, (i,)) for i in F),
                  "physical derivative")
            check(0 <= t*slope <= 4*y[0], "logarithmic slope")
            check(insert(y, 1-t) == insert(w, 1), "two masses")
            check(insert(y, -t) == w, "undo shift")
            if t and actual != y:
                negative.add("omit source rescaling")
            if y[0] != insert(w, t, 7)[0]:
                negative.add("omit last pair")
            if centre(physical_raw, -1) != actual:
                negative.add("reverse charge contact")
            if insert(w, -t, 1) != insert(w, t, 1):
                negative.add("reverse one line")
            for m in MASKS:
                degree = m.bit_count()
                scaled = Q(0) if degree % 2 else y[m]*(1-t)**(degree//2)
                check(scaled == actual[m], ("rescaling", case, t, m))
            for k in range(5):
                for s in combinations(F, k):
                    u = complete_coefficient(y, s)
                    check(u >= 0, "positive shift")
                    check(complete_coefficient(actual, s) == (1-t)**k*u, "pair factor")
            for r in MASS:
                if r <= t:
                    check(r**4*y[0] <= t**4*expected(r), "two-mass cost")
                    check(expected(r) <= y[0], "monotonicity")
    check(bool(live_zero), "vanishing vacuum with nonempty reading")
    check(len(negative) == 4, "all negative controls active")
    print("PASS", CHECKS, "exact exterior, vacuum and mass-response checks,",
          len(live_zero), "saturated nonzero examples,", len(negative), "negative controls")


if __name__ == "__main__":
    test()
