"""Exact Q8 finite-group control of the canonical marginal identities.

The analytic radius for the continuous SU(2) block is proved in the note.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod


def mul(a, b):
    # Signed quaternion basis 1,i,j,k uses (sign,axis) encoded by ±1..±4.
    positive = (
        (1, 2, 3, 4), (2, -1, 4, -3),
        (3, -4, -1, 2), (4, 3, -2, -1),
    )
    sign = (1 if a > 0 else -1) * (1 if b > 0 else -1)
    return sign * positive[abs(a) - 1][abs(b) - 1]


def inv(a):
    return a if abs(a) == 1 else -a


group = tuple(range(1, 5)) + tuple(range(-4, 0))
common_denominator = 4  # c=1/4; 4D is 24 times a point mass.
center_numerator = 1


def check_cycle(target, centers):
    n = len(target)
    full = (1 << n) - 1
    forest = Counter()
    derivative = Counter()
    loop_remainder = 0
    full_log_input = 0
    for gauges in product(group, repeat=n):
        d, k, marked = [], [], []
        for i, (x, peak) in enumerate(zip(target, centers)):
            v = mul(mul(gauges[i], x), inv(gauges[(i + 1) % n]))
            d.append(24 if v == peak else 0)
            k.append(d[-1] + center_numerator)
            # Zero-Haar-mean first source derivative at this edge.
            marked.append(int(v == peak) - int(v == -peak))
        loop_remainder += prod(d)
        full_log_input += prod(k)
        for mask in range(full):
            forest[mask] += prod(d[i] for i in range(n) if mask >> i & 1)
            for singled in range(n):
                if mask >> singled & 1:
                    derivative[mask, singled] += marked[singled] * prod(
                        d[i] for i in range(n) if mask >> i & 1 and i != singled)
    for mask in range(full):
        assert forest[mask] == 8 ** n * 3 ** mask.bit_count()
    assert not any(derivative.values())
    value = Fraction(full_log_input, 8 ** n * 4 ** n)
    remainder = Fraction(loop_remainder, 8 ** n * 4 ** n)
    assert value == 1 - Fraction(3, 4) ** n + remainder
    assert remainder <= 8 * Fraction(3, 4) ** n
    return value


if __name__ == '__main__':
    count = 0
    values = set()
    for n in (3, 4):
        for case in range(3):
            probes = tuple(group[(i * 2 + case) % 8] for i in range(n))
            first = tuple(group[(i * 3) % 8] for i in range(n))
            second = tuple(group[(i + case) % 8] for i in range(n))
            z1 = check_cycle(probes, first)
            z2 = check_cycle(probes, second)
            # Exact normalized, correlated hidden fine law and a signed insertion.
            normalization = 2 + 5
            avg = (2 * z1 + 5 * z2) / normalization
            marked = (2 * 3 * z1 - 5 * z2) / normalization
            assert abs(avg - 1) <= 9 * Fraction(3, 4) ** n
            assert abs(marked - Fraction(1, 7)) <= Fraction(11, 7) * 9 * Fraction(3, 4) ** n
            values.add(avg)
            count += 2
    assert len(values) > 1
    print(f'{count} exact Q8 cycle/gauge averages on triangles and squares')
    print('All proper forests, zero-mean edge derivatives, and signed normalized '
          'hidden-law controls passed')
