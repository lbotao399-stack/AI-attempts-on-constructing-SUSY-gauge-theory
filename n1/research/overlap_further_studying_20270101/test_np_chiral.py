"""Formal chiral contact and single-index checks over Q[r]/(r^2-r+1)."""
from fractions import Fraction as Q
from math import factorial


class Pair(tuple):
    def __new__(cls, a=0, b=0):
        return tuple.__new__(cls, (Q(a), Q(b)))

    def __add__(self, other):
        if not isinstance(other, Pair):
            other = Pair(other)
        return Pair(self[0]+other[0], self[1]+other[1])

    __radd__ = __add__

    def __neg__(self):
        return Pair(-self[0], -self[1])

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if not isinstance(other, Pair):
            other = Pair(other)
        a, b = self
        c, d = other
        return Pair(a*c-b*d, a*d+b*c+b*d)

    __rmul__ = __mul__

    def __truediv__(self, other):
        return self*Q(1, other)

    def __pow__(self, n):
        assert type(n) is int and n >= 0
        if n == 0:
            return Pair(1)
        return self*(self**(n-1))


K = 12
weights = [Pair(1)/2, Pair(0, 1)/2, Pair(1, -1)/2]


def log_even(a):
    assert a[0] == Pair(1)
    y = [Pair()]
    for n in range(1, K+1):
        y.append(a[n] - sum(j*y[j]*a[n-j] for j in range(1, n))/n)
    return y


def exp_even(a):
    assert a[0] == Pair()
    y = [Pair(1)]
    for n in range(1, K+1):
        y.append(sum(j*a[j]*y[n-j] for j in range(1, n+1))/n)
    return y


def mul_even(a, b):
    return [sum(a[i]*b[n-i] for i in range(n+1)) for n in range(K+1)]


def check():
    w = weights
    assert sum(w) == Pair(1)
    for n in [2, 4]:
        assert sum(x**n for x in w) == Pair()
    # The calibrated series for xi*F^2=1. Check all four low terms.
    y = [Pair(1)/factorial(2*k) for k in range(K+1)]
    c = log_even(y)
    assert c[1:5] == [Pair(Q(1, 2)), Pair(Q(-1, 12)),
                       Pair(Q(1, 45)), Pair(Q(-17, 2520))]
    assert (-56)*c[4] == 17*c[3]
    # Product of three independent copies of the same scalar subtraction.
    # Use a direct multiplication independent of log_even/exp_even.
    for a, b in [(23, -41), (10**20, 10**40+1), (-917, 74)]:
        def local(phi):
            return [sum(phi**(2*n)*a**(n-2*j)*b**j /
                        (factorial(n-2*j)*factorial(j))
                        for j in range(n//2+1)) for n in range(K+1)]

        raw = mul_even(y, local(Pair(1)))
        assert log_even(raw)[3:] == c[3:]
        assert exp_even(log_even(raw)) == raw
        assert raw[3]-raw[1]*raw[2]+raw[1]**3/3 == c[3]
        assert (raw[4]-raw[1]*raw[3]-raw[2]**2/2+
                raw[1]**2*raw[2]-raw[1]**4/4) == c[4]
        value = y
        for z in w:
            value = mul_even(value, local(z))
        assert value == y
        # Check the disjoint logarithm difference with distinct finite
        # counterterms at the three placements.
        for n in range(1, K+1):
            p = sum(z**(2*n) for z in w)
            d = [Pair((i+1)**2*a+(i-1)*b) if n <= 2 else Pair() for i in range(3)]
            singleton = log_even(raw)[n]
            combined = c[n] + sum(z**(2*n)*v for z, v in zip(w, d))
            measured = combined - sum(z**(2*n)*(singleton+v)
                                      for z, v in zip(w, d))
            assert measured == (Pair(1)-p)*c[n]
    print("Connected and translated sector identities through degree", 2*K)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
