"""Exact finite controls for the infinite example in inverse-moments.md."""

from fractions import Fraction as Q
from math import prod


def require(ok, case):
    if not ok:
        raise ValueError(f"inverse regression in {case}")


def p(j):
    return Q(1, 2**(2*j*(j+1)))


def residual(m, j):
    return prod(1-Q(2**j, 2**i) for i in range(m))


def check():
    count = 0
    for m in range(25):
        second, fourth = 0, 0
        for j in range(m+17):
            r = residual(m, j)
            if j < m:
                require(r == 0, "eliminated eigenvalue")
            else:
                k = j-m
                u = prod(1-Q(1, 2**s) for s in range(k+1, j+1))
                require(p(j)*r**4 == p(k)*u**4, "tail shift")
                require(Q(1, 4) <= u <= 1, "product floor")
                require(p(j)*r**2 <= Q(1, 2**j), "second majorant")
            second += p(j) * r**2
            fourth += p(j) * r**4
            count += 1
        require(second <= Q(2, 2**m), "second moment")
        require(Q(1, 256) <= fourth <= 2, "bounded nonvanishing fourth moment")
    for s in range(2, 18):
        n = 2**s
        j = n//2
        require(2*n*j-2*j*(j+1) == n*n//2 - n >= n*n//4, "dyadic obstruction")
    print(f"PASS {count} inverse-polynomial entries, 25 moment windows and 16 raw-power lower bounds")


if __name__ == "__main__":
    check()
