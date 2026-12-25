"""Exact finite replay of the subphysical filter and degree transfer."""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod


def spectral_cases():
    checks = 0
    heights = (Fraction(1, 4096), Fraction(1, 16), Fraction(1, 2))
    for height, probe, squared in product(heights, (*heights, Fraction(1)),
                                          (Fraction(j, 128) for j in range(129))):
        if height > probe:
            continue
        error = squared * (1 - squared) / (squared + height**2)**2
        assert error <= probe**2 / (height**2 * (squared + probe**2))
        checks += 1
    return checks


def sorted_cases():
    checks = 0
    values = [Fraction(0), Fraction(1, 2**20), Fraction(1, 81), Fraction(1, 8), Fraction(1)]
    for quartets in combinations_with_replacement(values, 7):
        for grade in range(quartets.count(0), 8):
            for radius, strength in product((Fraction(1, 3), Fraction(1, 9)),
                                            (Fraction(1, 7), Fraction(2, 3))):
                available = sum(value <= radius**2 for value in quartets)
                replacements = min(grade, available)
                sorted_weight = radius**(2 * replacements) * prod(quartets[replacements:])
                worst_grade = strength**(2 * grade) * prod(quartets[grade:])
                assert worst_grade <= (strength / radius)**(2 * grade) * sorted_weight
                checks += 1
    return checks


def derivative_cases():
    checks = 0
    for rank in range(1, 8):
        start = [Fraction(i, rank) for i in range(rank)]
        stop = [Fraction(i + 1, rank + 2) for i in range(rank)]
        velocity = [end - begin for begin, end in zip(start, stop)]
        maximum = max(map(abs, velocity))
        for time, grade in product((Fraction(0), Fraction(1, 3), Fraction(1)), range(1, rank + 1)):
            current = [begin + time * change for begin, change in zip(start, velocity)]
            derivative_squares = 0
            for indices in combinations(range(rank), grade):
                derivative = sum(velocity[j] * prod(current[k] for k in indices if k != j)
                                 for j in indices)
                derivative_squares += derivative**2
            previous = sum(prod(current[j]**2 for j in indices)
                           for indices in combinations(range(rank), grade - 1))
            assert derivative_squares <= grade * (rank - grade + 1) * maximum**2 * previous
            checks += 1
    return checks


def list_cases():
    arrays = (((0, 0, 0), 0), ((1, 0, 0), 1), ((3, 4, 0), 5), ((0, 4, 3), 5), ((6, 0, 8), 10))
    checks = 0
    for (left, left_norm), (right, right_norm) in product(arrays, repeat=2):
        input_error = sum((x - y)**2 for x, y in zip(left, right))
        output_error = sum(
            ((Fraction(left[i] * left[j], left_norm) if left_norm else 0)
             - (Fraction(right[i] * right[j], right_norm) if right_norm else 0))**2
            for i, j in product(range(3), repeat=2)
        )
        assert output_error <= 2 * input_error
        checks += 1
    for slots, t, z in product(range(1, 14), (Fraction(1, 40), Fraction(1, 4)),
                               (Fraction(1, 2), Fraction(1), Fraction(2))):
        rho = t / (1 + t)
        for grade in range(slots // 2 + 1):
            trials = slots - 2 * grade
            generating = z**(2 * grade) * sum(
                comb(trials, j) * rho**j * (1 - rho)**(trials - j) * z**j
                for j in range(trials + 1)
            )
            assert generating == z**(2 * grade) * ((1 + t * z) / (1 + t))**trials
            checks += 1
    return checks


if __name__ == "__main__":
    print(f"PASS {spectral_cases() + sorted_cases() + derivative_cases() + list_cases()} exact filter cases")
