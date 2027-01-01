"""Paired side-two Wilson heat check with all four signs. No dependencies."""
from fractions import Fraction as Q
from itertools import product
from math import factorial
from random import Random


def principal(a, subset):
    b = [[a[i][j] for j in subset] for i in subset]
    # Symmetric positive definite. Exact elimination, no pivoting.
    det = Q(1)
    for i in range(len(b)):
        diag = b[i][i]
        assert diag > 0
        det *= diag
        for j in range(i+1, len(b)):
            c = b[j][i]/diag
            for k in range(i+1, len(b)):
                b[j][k] -= c*b[i][k]
    return det


def bounds(r):
    # u = log r = twice preparation time. Positive log series.
    z = (r-1)/(r+1)
    u = 2*sum(z**(2*k+1)/(2*k+1) for k in range(10))
    # Round down to keep exact rational powers short.
    u = Q(int(u*10**7), 10**7)
    c = sum(13**k * u**(2*k)/factorial(2*k) for k in range(11))
    s = sum(13**k * u**(2*k+1)/factorial(2*k+1) for k in range(11))
    # Enclose c and s at the lower argument by Taylor tails.
    assert Q(1, 2) < u < Q(3, 2)
    assert 13*s > 3*c + Q(1, 100)
    extra_c = 2*13**11*u**22/factorial(22)
    extra_s = 2*13**11*u**23/factorial(23)
    assert (13*u*u)/(23*24) < Q(1, 2)
    assert 13*s > 3*(c+extra_c)
    assert extra_s > 0
    # c-3s is increasing from here on, by b''=13b>0.
    floor = lambda x: Q(int(x*10**10), 10**10)
    return floor(c+3*s), floor(1+4*s*s), floor(c-3*(s+extra_s))


def compare(r):
    a, single_squared, b = bounds(r)
    assert min(a, single_squared, b) > 0
    # e^{-uW} with each periodic hop on n=2 counted in both directions.
    ch, sh = (r+1/r)/2, (r-1/r)/2
    kernel = [[r**(-3)*ch**(4-(x^y).bit_count())*sh**((x^y).bit_count())
               for y in range(16)] for x in range(16)]
    assert principal(kernel, range(16)) == r**(-48)
    full = frozenset(range(16))
    sets = [frozenset(), full, frozenset({0}), full-{0},
            frozenset(i for i in full if i.bit_count() % 2),
            frozenset(i for i in full if not i.bit_count() % 2),
            frozenset(range(8)), frozenset({0, 1, 2, 4, 8})]
    rng = Random(305)
    for _ in range(32):
        sets.append(frozenset(rng.sample(list(range(16)), rng.randrange(1, 16))))
    minors = {u: principal(kernel, u) for u in sets}
    # One or both pair insertions in a cell. Left side is per color.
    for plus, minus in product(sets, repeat=2):
        left = r**48 * minors[plus] * minors[minus]
        h0 = 16-len(plus | minus)
        h1 = len(plus ^ minus)
        h2 = len(plus & minus)
        assert left**2 <= a**(2*h0) * single_squared**h1 * b**(2*h2)
    return len(sets)**2


def channels():
    # Both parities, including odd: only initial+entry+exit even survives.
    n = 0
    for parity, depth in product([0, 1], range(1, 6)):
        v, w, twist = [], [], []
        for i, j in product(range(1 << depth), repeat=2):
            if (i.bit_count()+j.bit_count()+parity) % 2:
                continue
            v.append(complex(i-7*j, 2-i))
            w.append(complex(1-i*j, i-j))
            twist.append((-1)**j.bit_count())
        assert set(twist) == {1, -1}
        sq = lambda z: int(z.real*z.real+z.imag*z.imag)
        cross = sum(x.conjugate()*y*s for x, y, s in zip(v, w, twist))
        assert sq(cross) <= sum(map(sq, v))*sum(map(sq, w))
        n += 1
    return n


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("enable assertions")
    print(channels(), "channel tests and",
          sum(compare(Q(r)) for r in (2, 3, 4)), "Wilson heat bounds passed")
