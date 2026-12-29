"""Polynomial test for the simultaneous change of equation contacts."""
from fractions import Fraction as Q
from itertools import product


def check(ok):
    if not ok:
        raise ValueError("transport test failed")


class Series(dict):
    """Coefficients of s^k times square-zero even markers indexed by a bit set."""

    def add(self, m, k, x):
        p = (m, k)
        self[p] = self.get(p, 0) + x
        if not self[p]:
            del self[p]

    def __add__(self, a):
        t = Series(self)
        for (m, k), x in a.items():
            t.add(m, k, x)
        return t

    def __sub__(self, a):
        return self + (-1)*a

    def __rmul__(self, a):
        return Series({i: a*x for i, x in self.items() if a*x})

    def __mul__(self, a):
        t = Series()
        for (m, k), x in self.items():
            for (n, l), y in a.items():
                if not m & n:
                    t.add(m | n, k+l, x*y)
        return t

    def integral(self):
        return Series({(m, k+1): Q(x, k+1) for (m, k), x in self.items()})

    def at(self, s):
        t = Series()
        for (m, k), x in self.items():
            t.add(m, 0, x * s**k)
        return t


def mark(i):
    return Series({(1 << i, 0): 1})


def exp(t):
    check(all(m for m, _ in t))
    p = val = Series({(0, 0): 1})
    k = 0
    while p:
        k += 1
        p = Q(1, k) * (p*t)
        val = val + p
    return val


def action(x, y):
    return x*x + 2*(x*y) - y*y + x*x*y + y*y*y


def step(a, b, x, y):
    # Two nonlinear vector fields whose linear parts do not commute.
    return (a - a*(y + 2*(x*y)) + b*(x*x + x),
            b - b*(x + x*y) - a*(y*y + x))


def test():
    hits = total = lost = tails = 0
    for q, axis in product((Q(3, 2), Q(1), Q(5, 3)), range(4)):
        u, v, w, p, j, k = map(mark, range(6))
        a = 1/q*u + v + (2-axis)/q*w
        b = (axis-1)*p + 1/q*j
        x0 = k + 1/q*u + 3*w - a
        y0 = 2*k - 2*w + 1/q*j - b
        x, y = x0, y0
        for _ in range(6):
            dx, dy = step(a, b, x, y)
            x, y = x0 + dx.integral(), y0 + dy.integral()
        dx, dy = step(a, b, x, y)
        check(x == x0 + dx.integral() and y == y0 + dy.integral())
        # The number is supplied by the Ward identity for Z = exp(action).
        number = ((2*x + 2*y + 2*(x*y))*dx +
                  (2*x - 2*y + x*x + 3*(y*y))*dy)
        scalar = -1*number.integral()
        target = exp(action(x0, y0))
        full = exp(scalar)*exp(action(x, y))
        check(full == target)
        check(full.at(1) == target)
        total += (1 << 6)
        # A derivative only on the starting input misses the next contact.
        frozen = exp(-1*number.at(0))*exp(action(x.at(1), y.at(1)))
        lost += len(frozen - target)
        tails += sum(1 for n, _ in scalar if n.bit_count() >= 4)
        # Check the mean over BOTH ordered current hits, with the signs of (3).
        xr, yr = x0 + a, y0 + b
        d2 = -1*(a*(yr - Q(1, 2)*b)) + b*(xr - Q(1, 2)*a)
        e2 = -1*(b*(xr - Q(1, 2)*a)) - a*(xr - Q(1, 2)*a)
        for got, want in ((x.at(1), d2), (y.at(1), e2)):
            for m in range(64):
                if m.bit_count() == 2:
                    check(got.get((m, 0), 0) == want.get((m, 0), 0))
                    hits += 1
    check(tails and lost)
    return total, hits, tails, lost


if __name__ == "__main__":
    print("PASS coefficients, two-root hits, terms of degree >=4, frozen failures", *test())
