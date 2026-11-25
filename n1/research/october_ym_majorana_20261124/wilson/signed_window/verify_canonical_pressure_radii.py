"""Certify the two Wilson canonical-radius bounds with integer enclosures."""
from itertools import combinations_with_replacement
from math import factorial, isqrt, prod

SCALE = 1 << 48


def ceil_div(a, b):
    return -(-a // b)


def cosines(n):
    """Enclose SCALE * cos(pi*j/n), with n a power of two."""
    values = [(SCALE, SCALE), (-SCALE, -SCALE)]
    while len(values) <= n:
        old = values
        half = len(old) - 1
        values = [None] * (2 * half + 1)
        for j in range(half):
            lo, hi = old[j]
            a = (SCALE + lo) * SCALE // 2
            b = ceil_div((SCALE + hi) * SCALE, 2)
            lower = isqrt(a)
            upper = isqrt(b)
            upper += upper * upper < b
            values[j] = (lower, upper)
            values[2 * half - j] = (-upper, -lower)
        values[half] = (0, 0)
    assert len(values) == n + 1
    return values


def symbols(weights):
    """Return multiplicity and SCALE squared times the monotone Wilson symbol."""
    for indices in combinations_with_replacement(range(len(weights)), 4):
        a, b, c, d = (weights[i] for i in indices)
        pairs = a * (b + c + d) + b * (c + d) + c * d
        multiplicity = 24 // prod(factorial(indices.count(i)) for i in set(indices))
        yield multiplicity, 2 * (SCALE * (a + b + c + d) + pairs)


def main():
    n = 8
    upper_w = [SCALE - lo for lo, _ in cosines(2 * n)[1::2]]
    upper_product = prod(value**count for count, value in symbols(upper_w))
    sites = n**4
    assert upper_product * 49729**(4 * sites) < (SCALE**2 * 100000**4)**sites
    print("exp(-integral(log(D))/4) > 49729/100000")

    n = 64
    lower_w = [SCALE - hi for _, hi in cosines(n)[:-1]]
    inverse_sum = 0
    cells = 0
    for count, value in symbols(lower_w):
        cells += count
        if value:
            inverse_sum += count * ceil_div(SCALE**2, isqrt(value))
        else:
            assert count == 1
    assert cells == n**4
    # Divide by SCALE*n^4, then add the separate origin-cell integral.
    assert (3 * inverse_sum + 2 * SCALE * n) * 625 < 3 * SCALE * n**4 * 169
    print("sqrt(integral(1/sqrt(D))) < 13/25")


if __name__ == "__main__":
    main()
