"""Order-two marked product on two length-two monomials.

Polynomials for the momentum coefficients have exponent order
(r1, r2, r3, r4) as in the three terms of LLC (6.33).
"""

from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, factorial

from pure_bf import COLORS, Jet, accumulate, add, combine, f, sub


def plus(*polys):
    out = defaultdict(int)
    for p in polys:
        for i, x in p.items():
            out[i] += x
    return {k: v for k, v in out.items() if v}


def neg(p):
    return {k: -x for k, x in p.items()}


def mul(*polys):
    out = ONE
    for p in polys:
        new = defaultdict(int)
        for i, x in out.items():
            for j, y in p.items():
                k = tuple(a+b for a, b in zip(i, j, strict=True))
                new[k] += x*y
        out = {k: v for k, v in new.items() if v}
    return out


ONE = {(0, 0, 0, 0): 1}
S, U, T, V = ({tuple(int(k == j) for k in range(4)): 1} for j in range(4))


def complement(p):
    return plus(ONE, neg(p))


# A contributes a,b and B contributes c,d. The matrices send each
# input shift to the two surviving positions. A is exhausted in the
# fan, and its second letter survives in the asymmetric term.
FAN = (
    (mul(S, complement(U)), neg(mul(T, U))),
    (neg(mul(S, V)), mul(T, complement(V))),
    (complement(mul(S, complement(U))), mul(T, U)),
    (mul(S, V), complement(mul(T, complement(V)))),
)
ASYM = (
    (mul(S, T), neg(V)),
    ({}, ONE),
    (complement(mul(S, plus(U, mul(complement(U), T)))), mul(V, complement(U))),
    (mul(S, U, complement(T)), mul(V, U)),
)


@cache
def integral(asym, exponents):
    a, b, c, d = exponents
    if asym:
        # r1 r2 r4 on two intervals and the (r3,r4) simplex.
        return Q(factorial(c)*factorial(d+1), (a+2)*(b+2)*factorial(c+d+3))
    # r1 r3 (1-r2-r4) and the fan symmetry factor.
    return Q(factorial(b)*factorial(d), 2*(a+2)*(c+2)*factorial(b+d+3))


@cache
def weights(asym, indices):
    current = {(0, 0): ONE}
    for index, (left, right) in zip(indices, ASYM if asym else FAN, strict=True):
        for step, count in zip(((1, 0), (0, 1)), index, strict=True):
            for _ in range(count):
                new = defaultdict(dict)
                for k, value in current.items():
                    new[k] = plus(new[k], mul(value, right))
                    j = add(k, step)
                    new[j] = plus(new[j], mul(value, left))
                current = new
    return {k: sum(w*integral(asym, i) for i, w in polynomial.items())
            for k, polynomial in current.items() if polynomial}


@cache
def ordered(asym, a, b, c, d):
    if asym:
        left, right = a.parity+c.parity+d.parity, b.parity
    else:
        left, right = a.parity+c.parity, b.parity+d.parity
    if left > 1 or right > 1:
        return {}
    out = {}
    indices = (a.index, b.index, c.index, d.index)
    total = tuple(sum(t) for t in zip(*indices, strict=True))
    for x, y in product(COLORS, repeat=2):
        if asym:
            if y != b.color:
                continue
            color = sum(f(x, c.color, r)*f(r, a.color, d.color) for r in COLORS)
            moves = b.parity*(c.parity+d.parity)
        else:
            color = f(x, a.color, c.color)*f(y, b.color, d.color)
            moves = b.parity*c.parity
        if not color:
            continue
        for k, scale in weights(asym, indices).items():
            for j in range(3):
                p, q = add(k, (2-j, j)), add(sub(total, k), (j, 2-j))
                factor = -color*scale*comb(2, j)*(-1)**(moves+j)
                accumulate(out, (Jet(left, x, p), Jet(right, y, q)), factor)
    return out


def quadratic_piece(asym, u, v):
    if len(u) != 2 or len(v) != 2:
        raise ValueError("two quadratic operands required")
    return combine(*(
        ((-1)**(i*u[0].parity*u[1].parity+j*v[0].parity*v[1].parity),
         ordered(asym, u[i], u[1-i], v[j], v[1-j]))
        for i, j in product(range(2), repeat=2)))


def piece(asym, p, q):
    return combine(*((c*d, quadratic_piece(asym, u, v))
                     for u, c in p.items() for v, d in q.items()))


def marked_two(p, q):
    return combine((1, piece(False, p, q)), (1, piece(True, p, q)))
