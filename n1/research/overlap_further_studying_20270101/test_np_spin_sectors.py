"""Finite-sector algebra checks for spin-sectors.md, independent of AP analytics."""
from fractions import Fraction as Q
from random import Random


def average(weights, vector):
    return sum(x*y for x, y in zip(weights, vector))


def square(x):
    return [v*v for v in x]


def signed_cube(seed):
    rng = Random(seed)
    n = 8
    mass = [Q(i+1, n*(n+1)//2) for i in range(n)]
    a = {0: [Q(1)]*n}
    x = [Q(rng.randrange(-5, 10), 7) for _ in range(n)]
    y = [Q(rng.randrange(-8, 4), 3) for _ in range(n)]
    v = [Q(3, 5)*(-1)**i for i in range(n)]
    for j in range(1, 16):
        cover = [j ^ (1 << i) for i in range(4) if (j >> i) & 1]
        lower = -4 if j == 15 else 0
        a[j] = [min(a[i][r] for i in cover)*Q(rng.randint(lower, 4), 4)
                for r in range(n)]
        if seed == 0:
            a[j] = [Q(0)]*n
        elif seed == 1:
            a[j] = [Q(1 if j != 15 else -1)]*n
    w = {i: [p*r for p, r in zip(mass, row)] for i, row in a.items()}
    count, zeros = 0, 0
    for i in range(15):
        for bit in range(4):
            j = i | (1 << bit)
            if j == i:
                continue
            count += 1
            left, right = w[i], w[j]
            bi, bj = sum(left), sum(right)
            assert all(abs(r) <= l for l, r in zip(left, right))
            assert abs(average(right, square(x))) <= average(left, square(x))
            assert average(right, [s*t for s, t in zip(x, y)])**2 <= (
                average(left, square(x))*average(left, square(y)))
            for order in range(1, 5):
                assert average(right, [r**(2*order) for r in v]) == bj*Q(9, 25)**order
            if not bi:
                zeros += 1
                assert not any(right)
                continue
            for vector in (x, y, v, square(v)):
                centered = average(right, vector)-bj/bi*average(left, vector)
                var = average(left, square(vector))/bi-(average(left, vector)/bi)**2
                assert centered**2 <= (bi**2-bj**2)*var
                if abs(bj) == bi or vector == square(v):
                    assert not centered
    assert count == 32
    return zeros


if __name__ == "__main__":
    null = sum(signed_cube(i) for i in range(32))
    assert null >= 28
    print("32 spin cubes with 1024 sign changes and", null, "null initial laws passed")
