"""Exact SU(2) pure BF relative jet operations in the BK triangle units.

Jets are ordinary derivatives, not Taylor coefficients.  Monomials use
even b followed by increasing odd c jets. No zero jet of c occurs in
the relative complex. Operations also accept the absolute alphabet to
test the color and ghost signs before restricting to relative invariants.
"""

from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, factorial
from typing import NamedTuple


B, C = 0, 1
E1, E2, Z = (1, 0), (0, 1), (0, 0)
COLORS = range(3)


class Jet(NamedTuple):
    parity: int
    color: int
    index: tuple[int, int]


Word = tuple[Jet, ...]
Poly = dict[Word, Q | int]


def add(a, b):
    return (a[0]+b[0], a[1]+b[1])


def sub(a, b):
    return (a[0]-b[0], a[1]-b[1])


def split(a):
    for r in product(range(a[0]+1), range(a[1]+1)):
        yield r, comb(a[0], r[0])*comb(a[1], r[1])


def f(a, b, c):
    if len({a, b, c}) != 3:
        return 0
    return 1 if (a-b) % 3 == 2 else -1


def color_entries(a, b):
    for d, e in product(COLORS, repeat=2):
        weight = sum(f(a, k, d)*f(b, k, e) for k in COLORS)
        if weight:
            yield d, e, weight


def accumulate(out, letters, coef=1):
    if not coef:
        return
    odd = [x for x in letters if x.parity]
    if len(set(odd)) != len(odd):
        return
    inv = sum(x > y for i, x in enumerate(odd) for y in odd[i+1:])
    word = tuple(sorted(letters))
    value = out.get(word, 0) + (-coef if inv % 2 else coef)
    if value:
        out[word] = value
    else:
        out.pop(word, None)


def combine(*parts):
    out = {}
    for scale, poly in parts:
        for w, c in poly.items():
            value = out.get(w, 0) + scale*c
            if value:
                out[w] = value
            else:
                out.pop(w, None)
    return out


def times(p, q):
    out = {}
    for w, c in p.items():
        for v, d in q.items():
            accumulate(out, w+v, c*d)
    return out


def axis(p, e):
    out = {}
    for w, c in p.items():
        for j, (parity, color, index) in enumerate(w):
            letter = Jet(parity, color, add(index, e))
            accumulate(out, w[:j] + (letter,) + w[j+1:], c)
    return out


def derivative(p, a):
    for k, e in zip(a, (E1, E2), strict=True):
        for _ in range(k):
            p = axis(p, e)
    return p


def trace(parity, other, a=Z, b=Z):
    out = {}
    for k in COLORS:
        accumulate(out, (Jet(parity, k, a), Jet(other, k, b)))
    return out


@cache
def moment(a, b, c, d):
    """Integral of (1-s)^a s^b t^c (1-t)^d over s,t >= 0, s+t <= 1."""
    numerator = sum(
        comb(a, k)*comb(d, l)*factorial(b+l)*factorial(c+k)*factorial(a-k+d-l)
        for k in range(a+1) for l in range(d+1))
    return Q(numerator, factorial(a+b+c+d+2))


@cache
def triangle(alpha, beta):
    """Full (z,w) derivative allocation between the two endpoint fields."""
    out = defaultdict(int)
    for i, x in split(alpha):
        for j, y in split(beta):
            out[add(i, j)] += x*y*moment(sum(i), sum(j), sum(sub(alpha, i)), sum(sub(beta, j)))
    return dict(out)


@cache
def by_translation(alpha, beta):
    """Independent recurrence from the one-sided Taylor formula and total translation."""
    if alpha == Z:
        return {k: Q(c, (sum(beta)+2)*(sum(k)+1)) for k, c in split(beta)}
    e = E1 if alpha[0] else E2
    lower = sub(alpha, e)
    out = defaultdict(int)
    for k, c in by_translation(lower, beta).items():
        out[k] += c
        out[add(k, e)] += c
    for k, c in by_translation(lower, add(beta, e)).items():
        out[k] -= c
    return {k: c for k, c in out.items() if c}


@cache
def tree_letter(a, relative=True):
    kind, color, alpha = a
    out = {}
    for i, coeff in split(alpha):
        j = sub(alpha, i)
        if relative and (i == Z or (kind == C and j == Z)):
            continue
        for x, y in product(COLORS, repeat=2):
            sign = f(color, x, y)
            if sign:
                accumulate(out, (Jet(C, x, i), Jet(kind, y, j)),
                           Q(coeff*sign, 2) if kind == C else coeff*sign)
    return out


@cache
def one_pair(left, right):
    if left.parity == C:
        if right.parity == C:
            return {}
        return one_pair(right, left)
    a, b = left.color, right.color
    alpha, beta = left.index, right.index
    total = add(alpha, beta)
    out = {}
    channels = ((C, C, 1),) if right.parity == C else ((C, B, 1), (B, C, -1))
    for d, e, color in color_entries(a, b):
        for i, weight in triangle(alpha, beta).items():
            j = sub(total, i)
            for first, second, orientation in channels:
                for x, y, sign in ((E1, E2, 1), (E2, E1, -1)):
                    accumulate(out, (Jet(first, d, add(i, x)), Jet(second, e, add(j, y))),
                               color*orientation*sign*weight)
    return out


def tree_word(w, relative=True):
    out = {}
    sign = 1
    for i, a in enumerate(w):
        for v, c in tree_letter(a, relative).items():
            accumulate(out, w[:i]+v+w[i+1:], sign*c)
        if a.parity:
            sign = -sign
    return out


def loop_word(w):
    out = {}
    for i, a in enumerate(w):
        for j in range(i+1, len(w)):
            b = w[j]
            kernel = one_pair(a, b)
            if not kernel:
                continue
            before = sum(x.parity for x in w[:i])
            between = sum(x.parity for x in w[i+1:j])
            exponent = a.parity*before + b.parity*(before+between)
            rest = w[:i]+w[i+1:j]+w[j+1:]
            for v, c in kernel.items():
                accumulate(out, v+rest, -c if exponent % 2 else c)
    return out


def tree(p, relative=True):
    return combine(*((c, tree_word(w, relative)) for w, c in p.items()))


def loop(p):
    return combine(*((c, loop_word(w)) for w, c in p.items()))


def quadratic_tower():
    return (trace(B, B), trace(B, C, Z, E1), trace(B, C, Z, E2), trace(C, C, E1, E2))
