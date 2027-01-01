"""Finite checks of slab-moments.md and one-pair-volume.md."""
from fractions import Fraction as Q
from itertools import product
from math import comb


def points(m, b, t, s):
    return [(j*b + (t if j % 2 == 0 else b-s), j % 2)
            for j in range(m)]


def geometry():
    for j in range(1, 8):
        m, h = 2**j, 5
        b = 20*4**j
        for t, s in product((h, b//3, b-h), (h+1, b//4, b-h)):
            mid = Q(s+t, 2)
            assert [(x+Q(s-t, 2), refl) for x, refl in points(m, b, t, s)] == (
                points(m, b, mid, mid))
        for bits in product((0, 1), repeat=j):
            block = [(0, 0)]
            for i, right in enumerate(bits):
                gap = h*4**i
                backward = [(-x, 1-refl) for x, refl in reversed(block)]
                pair = [block, backward] if right else [backward, block]
                block = [(x+sign*gap, refl)
                         for sign, word in zip((-1, 1), pair) for x, refl in word]
                assert block == [(-x, 1-p) for x, p in reversed(block)]
            assert len(block) == m and sum(p for _, p in block) == m//2
            assert all(y-x >= 2*h for (x, _), (y, _) in zip(block, block[1:]))
            height = 10*(1+max(abs(x) for x, _ in block))
            tilted = sorted(x+y for x, _ in block for y in (-height, height))
            assert min(v-u for u, v in zip(tilted, tilted[1:])) >= 2*h
        for xi in (Q(0), Q(2, 11), Q(3)):
            total = 0
            for k in range(m+1):
                val = xi**(k//2)*xi**((m-k)//2)
                if k % 2:
                    val *= xi
                assert val == xi**(m//2)
                total += (-1)**k*comb(m, k)*val
            assert total == 0


# Int-valued 2 by 2 transfer matrices, row-major.
def mul(a, b):
    return tuple(a[2*i]*b[j]+a[2*i+1]*b[2+j] for i, j in product(range(2), repeat=2))


def power(a, n):
    u = (1, 0, 0, 1)
    for _ in range(n):
        u = mul(u, a)
    return u


def trace(a):
    return a[0]+a[3]


def reflected(a):
    return a[0], a[2], a[1], a[3]


def filled(a, d, m, b, t):
    half = mul(mul(power(d, t), a), power(d, b-t))
    return trace(power(mul(half, reflected(half)), m//2))


def checks():
    total = 0
    for a, d, m in product(((2, -7, 4, 1), (1, 2, 2, -4), (0, 1, 1, 0)),
                            ((3, 1, 1, 2), (2, 0, 0, 1), (1, 0, 0, 1)),
                            (2, 4, 8, 16)):
        b = 20
        vals = [filled(a, d, m, b, t) for t in range(b+1)]
        for s, t in product(range(1, b), repeat=2):
            if (s+t) % 2 == 0:
                assert vals[s]*vals[t] >= vals[(s+t)//2]**2
                total += 1
        for h in (1, 3, 6):
            assert max(vals[h:b-h+1]) == max(vals[h], vals[b-h])
            if m > 2:
                for first, idx in ((a, b-h), (reflected(a), h)):
                    # shifted half-cell width b with a block of half-width h
                    pair = mul(mul(first, power(d, 2*h)), reflected(first))
                    k = b-h
                    assert vals[idx] == filled(pair, d, m//2, 2*k, k)
    return total


def slow_mode():
    # The slow transfer eigenvalue tends to one per step.
    # At a whole turn the ratio stays away from one.
    for size in (64, 128, 256):
        for r in (Q(size-1, size), Q(size**2-1, size**2)):
            z = 1+r**size
            pair = lambda t: (r**t+r**(size-t))/z
            assert min(map(pair, range(size))) == pair(size//2)
            assert pair(1) >= 1-Q(1, size)
            if r == Q(size-1, size):
                assert pair(size//2) < Q(9, 10)
            else:
                assert pair(size//2) > 1-Q(1, size)


if __name__ == "__main__":
    geometry()
    slow_mode()
    print("Slab endpoints through 128 cells, column parity, slow modes and",
          checks(), "matrix midpoint inequalities passed")
