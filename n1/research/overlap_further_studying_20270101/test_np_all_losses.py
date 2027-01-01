"""Finite controls of the precision and loss induction in All losses."""

from itertools import product
from math import factorial
from fractions import Fraction as Q


def minimal_cost(m, a):
    if m < 0:
        return 1
    if m == 0:
        return 0
    return min(m, a)


def all_losses():
    count = 0
    for a in range(1, 16):
        for x, y in product(range(-20, 21), repeat=2):
            m = x+y
            if m < a:
                continue
            zx, zy = minimal_cost(x, a), minimal_cost(y, a)
            assert zx+zy >= a
            if zx+zy == a:
                assert ((x == 0 or y == 0) or (m == a and x > 0 and y > 0))
                assert x >= 0 and y >= 0
            count += 1
    return count


def trace_moments():
    count = 0
    for size in range(1, 15):
        n = range(size+1, size+size//2+2)
        for r in range(size//2+1):
            v = [factorial(2*k)//factorial(2*k-r) for k in n]
            # An r-th order derivative of (z.z)^n along a fixed unit radius.
            s = Q(0)
            for j, y in zip(n, v, strict=True):
                t = Q(y)
                for k in n:
                    if j != k:
                        t *= Q(-k, j-k)
                s += t
            assert s == int(r == 0)
            count += 1
    return count


def tail():
    count = 0
    for ratio, width, d in product((2, 3, 5), (8, 14, 30), range(2, 9)):
        g = Q(1, ratio**width)
        v, r = g**d, g**d
        for _ in range(10*width):
            v = v/ratio + g*r+g**(d+1)
            r = g**d+v+g*r
        assert v <= 6*g**(d+1) and r <= 2*g**d
        count += 1
    return count


def ranks():
    count = 0
    for dims in product(range(4), repeat=4):
        for a, b, c in product(range(4), repeat=3):
            if a > dims[0] or a+b > dims[1] or b+c > dims[2] or c > dims[3]:
                continue
            for i, r in enumerate((a, b, c)):
                if r:
                    assert dims[i]*dims[i+1]
            if not any(x*y for x, y in zip(dims, dims[1:])):
                assert not (a or b or c)
            count += 1
    return count


if __name__ == "__main__":
    print("All losses:", all_losses(), trace_moments(), tail(), ranks())
