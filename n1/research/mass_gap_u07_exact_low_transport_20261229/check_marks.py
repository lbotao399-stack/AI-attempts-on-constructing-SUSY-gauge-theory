"""Exact complex tests of both endpoint substitutions and the paid event.

The examples have the GW circle, charge and chiral identities. They are
small spectral models. They do not sample the SU(2) link measure.
"""
from collections import Counter
from fractions import Fraction as Q
from math import isqrt
from random import Random
from typing import NamedTuple


COUNTS = Counter()
SEED = 202612292218
RNG = Random(SEED)


def check(kind, p):
    if not p:
        raise ArithmeticError(kind)
    COUNTS[kind] += 1


class C(NamedTuple):
    re: Q = Q(0)
    im: Q = Q(0)

    def __add__(self, y):
        return C(self.re + y.re, self.im + y.im)

    def __sub__(self, y):
        return C(self.re - y.re, self.im - y.im)

    def __mul__(self, y):
        return C(self.re*y.re-self.im*y.im, self.im*y.re+self.re*y.im)

    def bar(self):
        return C(self.re, -self.im)

    def scale(self, a):
        return C(a*self.re, a*self.im)

    def sq(self):
        return self.re**2+self.im**2

    def inv(self):
        return self.bar().scale(1/self.sq())


ZERO, ONE = C(), C(Q(1))
DIRECTIONS = (ONE, C(Q(0), Q(1)), C(Q(3, 5), Q(4, 5)), C(-Q(5, 13), Q(12, 13)))
# D is diagonal on four spin entries per block with chirality i -> i xor 2.
# The inverse charge pairs 0 with 1 and 2 with 3 with antisymmetric signs.
CIRCLE = ((0, 1, 1), (3, 4, 5), (3, 4, 5), (4, 3, 5), (12, 5, 13), (1, 0, 1))
D = tuple(C(Q(c*c, t*t), Q(c*s*(-1)**(j//2), t*t))
          for c, s, t in CIRCLE for j in range(4))
GRID = sorted(set(z.sq() for z in D))
HALF = len(D)//2
LOW = Q(3, 5)
CAP = Q(3, 5)
L = Q(5, 4)


def check_circle():
    for i, z in enumerate(D):
        check("GW", z.re == z.sq())
        check("charge", z == D[i ^ 1])
        check("chirality", z.bar() == D[i ^ 2])
        check("closed threshold", (z.sq() <= LOW**2) == (i < HALF))
    check("genuine tie", sum(z.sq() == LOW**2 for z in D) == 8)
    check("massless kernel", sum(z == ZERO for z in D) == 4)
    check("top height", sum(z == ONE for z in D) == 4)


def sq(v):
    return sum(z.sq() for z in v)


def root_bound(x):
    d = 2**96
    b = isqrt(x.numerator*d*d // x.denominator)
    if b*b*x.denominator == x.numerator*d*d:
        return Q(b, d)
    check("outward rounding", Q(b, d)**2 < x < Q(b+1, d)**2)
    return Q(b+1, d)


def row():
    return tuple(C(Q(RNG.randint(-4, 4), 7), Q(RNG.randint(-4, 4), 7)) for _ in D)


def observer(state, j):
    if state == 2 and not j:
        return Q(0), Q(0), ZERO
    if state == 1 and j % 3 == 2:
        return Q(3, 5), Q(4, 5), DIRECTIONS[j % 4]
    b, s, t = ((4, 3, 5), (12, 5, 13), (1, 0, 1))[j % 3]
    return Q(b, t), Q(s, t), DIRECTIONS[j % 4]


def replace(state, u):
    # The normalized row is N = (b, s*z). An exact zero singular value
    # gives a zero row. Other singular values may be arbitrarily small.
    r = (CAP, Q(4, 5), Q(1))[state]
    lam = CAP / max(CAP, r)
    coeff, lo, hi = [], [], []
    for j in range(HALF):
        b, s, z = observer(state, j)
        check("row support", b*b+s*s == int(bool(b or s)))
        q = 1-b*b
        check("clamped", lam**2*q <= CAP**2)
        a = C(b/(1-lam*q))
        t = z.bar().scale(s*(1-lam)/(1-lam*q))
        check("inverse first component", a.scale(1-lam*q) == C(b))
        check("inverse second component", t + (z.bar()*a).scale(lam*b*s) == z.bar().scale(s))
        check("right inverse", a.scale(b)+(z*t).scale(s) == C(b*b+s*s))
        h = a*u[j] + t*u[HALF+j]
        coeff.append(h)
        lo.append(h.scale(b))
        hi.append((h*z).scale(s))
    w = tuple(lo+hi)
    check("output bound", sq(coeff) <= L*L*sq(u))
    check("row norm", sq(w) == sq(coeff))
    if not state:
        check("all low columns exact", w[:HALF] == u[:HALF])
    return w


def marks(u, v, mass, fine):
    result = dict.fromkeys(GRID, ZERO)
    for i, lam in enumerate(D):
        inv = (C(mass)+lam.scale(1-mass)).inv()
        green = (ONE-lam)*inv
        z = green.scale(1-mass) + (ONE if fine else ZERO)
        check("contact placement", z == (inv if fine else inv-ONE))
        h2 = lam.sq()+mass**2*(1-lam.sq())
        check("one line", h2*z.sq() <= 1)
        val = (u[i]*z*v[i ^ 1]).scale((-1)**i)
        result[lam.sq()] += val
    return result


def verify():
    check_circle()
    seen = Counter()
    for case in range(9):
        # The rows can depend on the same state that chooses the event.
        rows = [(row(), row()) for _ in range(3)]
        weights = (Q(79, 89), Q(7, 89), Q(3, 89))
        check("tilt", sum(weights) == 1)
        r2 = max(sq(v) for pair in rows for v in pair)
        price = (1+L*L)*r2
        for mass in (Q(1, 257), Q(2, 5), Q(1)):
            for fine in (False, True):
                mean = Q(0)
                for state, (u, v) in enumerate(rows):
                    changed = replace(state, u), replace(state, v)
                    r, s = changed
                    check("projection on rows", replace(state, r) == r and replace(state, s) == s)
                    before = marks(u, v, mass, fine)
                    after = marks(r, s, mass, fine)
                    swap = marks(s, r, mass, fine)
                    error = Q(0)
                    for x in GRID:
                        check("skew", after[x] + swap[x] == ZERO)
                        z = before[x]-after[x]
                        if not state and x <= LOW**2:
                            check("both endpoints exact", z == ZERO)
                        if state and x <= LOW**2 and z != ZERO:
                            seen["bad"] += 1
                        if not state and x > LOW**2 and z != ZERO:
                            seen["high"] += 1
                        if x == 1:
                            check("top contact", fine or before[x] == after[x] == ZERO)
                        error += root_bound(z.sq())
                    check("history cap", error <= price/(mass if state else LOW))
                    mean += weights[state]*error
                check("mean cap", mean <= price*(1/LOW + (1-weights[0])/mass))
    check("genuine low failure", seen["bad"] > 0)
    check("genuine high change", seen["high"] > 0)


if __name__ == "__main__":
    verify()
    print("PASS", sum(COUNTS.values()), "exact checks in", len(COUNTS), "groups, seed", SEED)
