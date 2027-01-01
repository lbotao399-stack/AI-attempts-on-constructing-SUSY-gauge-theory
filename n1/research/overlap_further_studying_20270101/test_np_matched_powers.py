"""Check the matched-power interpolation against exact colored contractions."""

from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod


def triples(n):
    for i in range(n+1):
        for j in range(n-i+1):
            yield i, j, n-i-j


def fact(c):
    return prod(map(factorial, c))


def dfact(n):
    return prod(range(n, 0, -2))


def tensor(c):
    if any(k % 2 for k in c):
        return Q(0)
    n = sum(c)//2
    return Q(factorial(n)*fact(c), factorial(2*n)*fact(k//2 for k in c))


def plus(a, b):
    return tuple(x+y for x, y in zip(a, b, strict=True))


def brute(n, a, b):
    r = sum(a)
    if 2*n < r:
        return Q(0)
    # Ordered residual color multiplicities after selecting fixed color tuples.
    z = 2*n-r
    cross = sum(tensor(plus(c, a))*tensor(plus(c, b))*factorial(z)/fact(c)
                for c in triples(z))
    d = prod(2*k*(2*k+1) for k in range(1, n+1))
    return cross*comb(2*n, r)**2*factorial(z)/d


def sphere(n, a, b):
    # Expand the derivative of (z.z)^n before evaluation at unit z.
    r = sum(a)
    out = Q(0)
    for k in triples(n):
        if any(2*x < y for x, y in zip(k, b, strict=True)):
            continue
        power = tuple(2*x-y for x, y in zip(k, b, strict=True))
        colors = plus(power, a)
        if any(x % 2 for x in colors):
            continue
        integral = Q(prod(dfact(x-1) for x in colors), dfact(sum(colors)+1))
        out += Q(factorial(n)*fact(2*x for x in k), fact(k)*fact(power))*integral
    return out/factorial(r)**2


def run():
    count = checks = 0
    for r in range(4):
        for a, b in product(triples(r), repeat=2):
            seq = []
            for n in range(10):
                got = brute(n, a, b)
                assert got == sphere(n, a, b)
                seq.append(got)
                count += 1
            assert sum(c*v for c, v in zip((35, -84, 70, -20), seq[4:8], strict=True)) == int(r == 0)
            for _ in range(r+1):
                seq = [y-x for x, y in zip(seq[:-1], seq[1:], strict=True)]
            assert not any(seq)
            checks += 1
    # Omitting the number of choices gives a nonconstant partial trace.
    a = (2, 0, 0)
    assert len({brute(n, a, a)/comb(2*n, 2) for n in range(4, 8)}) == 4
    return count, checks


if __name__ == "__main__":
    print("Matched powers: %d colored contractions, %d polynomial tests" % run())
