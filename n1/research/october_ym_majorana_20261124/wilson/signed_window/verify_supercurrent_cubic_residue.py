"""Compare all cubic spin-matrix coefficients with the original six-plane Wick sum."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import factorial, prod


axes = range(4)
planes = tuple(combinations(axes, 2))


@cache
def clifford(word):
    inversions = sum(i > j for k, i in enumerate(word) for j in word[k + 1:])
    return (-1) ** inversions, tuple(i for i in axes if word.count(i) % 2)


@cache
def sphere_mean(indices):
    counts = Counter(indices)
    if any(k % 2 for k in counts.values()):
        return Fraction()
    numerator = prod(prod(range(1, k, 2)) for k in counts.values())
    return Fraction(numerator, prod(range(4, 4 + len(indices), 2)))


def reflected_plane(i, j, k, l):
    # Exterior square of I-2nn^T. The terms with four n's cancel.
    return (
        (int(i == k and j == l) - int(i == l and j == k), ()),
        (-2 * (i == k), (j, l)), (-2 * (j == l), (i, k)),
        (2 * (i == l), (j, k)), (2 * (j == k), (i, l)),
    )


def wick_coefficients(mu, nu):
    result = defaultdict(Fraction)
    for i, j in planes:
        for k, l in planes:
            for coeff, angular in reflected_plane(i, j, k, l):
                if not coeff:
                    continue
                for h in axes:
                    sign, blade = clifford((i, j, mu, h, nu, k, l))
                    for powers in combinations_with_replacement(axes, 3):
                        # Sphere area and the three-color propagator yield 3/pi^2.
                        weight = sphere_mean(tuple(sorted(angular + (h,) + powers)))
                        multinomial = prod(factorial(n) for n in Counter(powers).values())
                        result[powers, blade] += 3 * coeff * sign * weight / multinomial
    return {key: value for key, value in result.items() if value}


def closed_coefficients(mu, nu):
    result = defaultdict(Fraction)

    def add(powers, word, coeff):
        sign, blade = clifford(word)
        result[tuple(sorted(powers)), blade] += Fraction(coeff * sign, 8)

    for i in axes:
        for h in axes:
            add((i, i, h), (h,), 3 * (mu == nu))
            add((i, i, h), (mu, nu, h), -1)
        add((i, i, nu), (mu,), 1)
        add((i, i, mu), (nu,), -1)
        add((mu, nu, i), (i,), -2)
    return {key: value for key, value in result.items() if value}


if __name__ == "__main__":
    for mu in axes:
        for nu in axes:
            measured = wick_coefficients(mu, nu)
            assert measured == closed_coefficients(mu, nu), (mu, nu)
    single = 6 * wick_coefficients(1, 1)[(0, 0, 0), (0,)]
    assert single == Fraction(3, 2)
    print("All 16 cubic spin matrices agree. Projected cubic pairing times pi^2:", single)
