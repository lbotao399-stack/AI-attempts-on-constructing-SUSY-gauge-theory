#!/usr/bin/env python3
"""Exact Q(omega) checks for overlap_origin_fisher_fourier_dec17.md."""

from fractions import Fraction
from itertools import product


def eadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def emul(x, y):
    # omega^2=-1-omega
    return (x[0] * y[0] - x[1] * y[1],
            x[0] * y[1] + x[1] * y[0] - x[1] * y[1])


def escale(q, x):
    return (q * x[0], q * x[1])


def econj(x):
    # conjugate(omega)=omega^2=-1-omega
    return (x[0] - x[1], -x[1])


def enorm2(x):
    value = emul(x, econj(x))
    assert value[1] == 0
    return value[0]


def omega_power(n):
    return [(Fraction(1), Fraction(0)),
            (Fraction(0), Fraction(1)),
            (Fraction(-1), Fraction(-1))][n % 3]


POINTS = list(product(range(3), repeat=4))
SIZE = len(POINTS)


def dot_mod3(k, s):
    return sum(a * b for a, b in zip(k, s)) % 3


def fourier(values):
    answer = {}
    for k in POINTS:
        total = (Fraction(0), Fraction(0))
        for s, value in zip(POINTS, values):
            total = eadd(total, escale(value, omega_power(-dot_mod3(k, s))))
        answer[k] = escale(Fraction(1, SIZE), total)
    return answer


def mean(values):
    return sum(values, Fraction(0)) / SIZE


def variance(values):
    average = mean(values)
    return sum((x - average) ** 2 for x in values) / SIZE


def check_parseval_arbitrary():
    values = [Fraction(2 * s[0] - 3 * s[1] + s[2] * s[3] - 4)
              for s in POINTS]
    transformed = fourier(values)
    total_power = sum(enorm2(x) for x in transformed.values())
    assert total_power == sum(x * x for x in values) / SIZE
    nonzero_power = sum(enorm2(x) for k, x in transformed.items()
                        if k != (0, 0, 0, 0))
    assert transformed[(0, 0, 0, 0)] == (mean(values), Fraction(0))
    assert nonzero_power == variance(values)


def check_persistent_character():
    # 2 Re(omega^s0): values 2,-1,-1, independent of other coordinates.
    values = [Fraction(2 if s[0] == 0 else -1) for s in POINTS]
    transformed = fourier(values)
    assert mean(values) == 0
    assert variance(values) == 2
    support = {k: value for k, value in transformed.items()
               if enorm2(value) != 0}
    assert set(support) == {(1, 0, 0, 0), (2, 0, 0, 0)}
    assert enorm2(support[(1, 0, 0, 0)]) == 1
    assert enorm2(support[(2, 0, 0, 0)]) == 1

    # Adding a common physical score changes only the zero character.
    shifted = [x + 7 for x in values]
    shifted_transform = fourier(shifted)
    assert shifted_transform[(0, 0, 0, 0)] == (Fraction(7), Fraction(0))
    assert all(shifted_transform[k] == transformed[k]
               for k in POINTS if k != (0, 0, 0, 0))
    assert variance(shifted) == variance(values)


def check_orthogonal_character_addition():
    first = [Fraction(2 if s[0] == 0 else -1) for s in POINTS]
    second = [Fraction(2 if s[1] == 0 else -1) for s in POINTS]
    combined = [a + 2 * b for a, b in zip(first, second)]
    assert variance(combined) == variance(first) + 4 * variance(second)
    transformed = fourier(combined)
    power = sum(enorm2(x) for k, x in transformed.items()
                if k != (0, 0, 0, 0))
    assert power == variance(combined) == 10


def main():
    check_parseval_arbitrary()
    check_persistent_character()
    check_orthogonal_character_addition()
    print("PASS: exact (Z/3Z)^4 Parseval, zero-character removal,")
    print("persistent block-alias score, and orthogonal character addition")


if __name__ == "__main__":
    main()
