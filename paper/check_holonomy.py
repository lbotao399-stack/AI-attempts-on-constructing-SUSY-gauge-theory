#!/usr/bin/env python3
"""Rigorous bounds for the flat adjoint Pfaffian in reflection-test.md.

Every interval is closed, with integer endpoints in units of 2^(-256).
Only integer arithmetic is used, including for the square roots.  Two
independent mode enumerations must give intersecting enclosures.
"""
from itertools import product
from math import comb, isqrt, prod

S = 1 << 256


def up(x, y):
    return -((-x) // y)


class I:
    def __init__(self, lo, hi):
        if lo > hi:
            raise ValueError("empty interval")
        self.lo, self.hi = lo, hi

    def __add__(self, y):
        y = lift(y)
        return I(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return y + (-self)

    def __mul__(self, y):
        y = lift(y)
        v = [a*b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return I(min(v) // S, up(max(v), S))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = lift(y)
        if y.lo <= 0:
            raise ValueError("denominator need not be positive")
        return self * I((S*S) // y.hi, up(S*S, y.lo))

    def root(self):
        lo, hi = isqrt(S*self.lo), isqrt(S*self.hi)
        return I(lo, hi + (hi*hi != S*self.hi))

    def __pow__(self, e):
        if e == 0:
            return lift(1)
        h = self ** (e//2)
        return h*h*self if e % 2 else h*h

    def between(self, lo, hi, den):
        if not lo*S < self.lo*den <= self.hi*den < hi*S:
            raise ArithmeticError((self.lo, self.hi, lo, hi, den))


def lift(x):
    if isinstance(x, int):
        return I(x*S, x*S)
    if not isinstance(x, I):
        raise TypeError(x)
    return x


def cosine(i):
    """cos(pi i/16), with quadrant reduction before each half angle."""
    i %= 32
    if i > 16:
        return cosine(32-i)
    if i > 8:
        return -cosine(16-i)
    if i in (0, 8):
        return lift(int(i == 0))
    return ((1+cosine(2*i))/2).root()


def raw(j):
    """All 3 times 4^4 color-momentum modes. One spin Pfaffian per mode."""
    def factor(i, k, l, t, charge):
        c = [cosine(8*w+4) for w in (i, k, l)]
        c.append(cosine(8*t+4+charge*j))
        b = 3-sum(c)
        r = (b*b+sum(1-x*x for x in c)).root()
        return (1+b/r)/2

    return prod(factor(*p, q) for p in product(range(4), repeat=4) for q in (-1, 0, 1))


def charged(j):
    """Group the 64 spatial momenta by the number of negative cosines."""
    def factor(m, t):
        d = 3-(3-2*m)*lift(2).root()/2
        c = cosine(8*t+4+j)
        r = (d*d+lift(5)/2-2*d*c).root()
        return ((1+(d-c)/r)/2)**(16*comb(3, m))

    return prod(factor(m, t) for m in range(4) for t in range(4))


def run():
    # N=2. The physical kernel itself fails at two closed-half histories.
    diag = ((1+lift(3)/lift(13).root())/2)**2
    off = (1+lift(2)/lift(7).root())*(1+lift(4)/lift(19).root())/4
    (off-diag).between(2717, 2718, 10**6)
    ((off/diag)**16).between(1053, 1054, 1000)
    print("N=2: 1053/1000 < Pf(off)/Pf(diag) < 1054/1000")

    # N=4. Normalize by the diagonal only after taking the whole product.
    direct = [raw(j) for j in range(8)]
    block = [charged(j) for j in range(8)]
    a = [x/direct[0] for x in direct]
    b = [x/block[0] for x in block]
    for j in range(8):
        # Include the neutral color, and compare absolute Pfaffians too.
        y = block[j]*block[0].root()
        if max(direct[j].lo, y.lo) > min(direct[j].hi, y.hi):
            raise ArithmeticError("inconsistent multiplicities")
        if max(a[j].lo, b[j].lo, a[-j].lo) > min(a[j].hi, b[j].hi, a[-j].hi):
            raise ArithmeticError("inconsistent normalized values")
    for row in a, b:
        for j, lower in enumerate((94993221837827, 83651681805535,
                                   73322868782085, 69328740659643), 1):
            row[j].between(lower, lower+1, 10**14)
        eig = sum((-1)**j*row[j] for j in range(8))
        eig.between(-76969115, -76969108, 10**14)
        for i in range(8):
            val = sum((-1)**(j+i)*row[(j-i) % 8] for j in range(8))
            val.between(-76969115, -76969108, 10**14)
    print("N=4: 8 histories, 768 modes each; grouped and direct products agree")
    print("All signed rows: -76969115/10^14 < eigenvalue < -76969108/10^14")


if __name__ == "__main__":
    run()
