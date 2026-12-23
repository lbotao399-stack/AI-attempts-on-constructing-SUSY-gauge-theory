"""Exact finite spectral and mixed-law checks for the forward quartet bound."""

from fractions import Fraction
from itertools import product
from math import prod


def quartet(cayley_strength, parameter, is_null):
    """Return the contact-stripped Pfaffian and squared response for a quartet.

    The four-dimensional example consists of two copies of the circle block
    [[1, -parameter], [parameter, 1]] / (1 + parameter**2).
    The square root of the determinant of the shifted four-dimensional
    matrix is the determinant of one shifted block on the positive branch.
    For the null quartet the microscopic matrix is zero.
    """
    strength = cayley_strength / (1 - cayley_strength)
    if is_null:
        return strength**2 / (1 + strength)**2, Fraction(0)
    diagonal = Fraction(1, 1 + parameter**2) + strength
    off_diagonal = Fraction(parameter, 1 + parameter**2)
    determinant = diagonal**2 + off_diagonal**2
    response_diagonal = (1 + strength) * (1 - strength * diagonal / determinant)
    response_off_diagonal = (1 + strength) * strength * off_diagonal / determinant
    return (
        determinant / (1 + strength)**2,
        response_diagonal**2 + response_off_diagonal**2,
    )


def check_field_laws():
    checks = 0
    spectrum = [(value, False) for value in (0, 1, 3, 200, 10**6)]
    spectrum.append((0, True))
    for strength, factor, blocks in product(
        (Fraction(1, 100), Fraction(1, 17), Fraction(1, 6)),
        (Fraction(3, 2), Fraction(2), Fraction(5)),
        product(spectrum, repeat=3),
    ):
        initial = [quartet(strength, *block) for block in blocks]
        later = [quartet(factor * strength, *block) for block in blocks]
        weight = prod(value for value, _ in initial)
        vacuum = prod(quartet(Fraction(0), *block)[0] for block in blocks)
        later_weight = prod(value for value, _ in later)
        squared_values = [squared for _, squared in initial]
        forward = later_weight / weight
        assert forward == prod(1 + (factor**2 - 1) * (1 - squared) for squared in squared_values)
        assert prod(squared_values) == vacuum / weight
        assert later_weight - vacuum >= factor**2 * (weight - vacuum)
        checks += 3
        for threshold in (Fraction(1, 100), Fraction(1, 4), Fraction(1, 2), min(squared_values)):
            if min(squared_values) <= threshold:
                assert forward - 1 >= (factor**2 - 1) * (1 - threshold)
                checks += 1
    return checks


def check_mixed_laws():
    checks = 0
    for strength, factor, vacuum_weight, resonant_weight, saturated_weight, parameter in product(
        (Fraction(1, 101), Fraction(1, 13)),
        (Fraction(3, 2), Fraction(2), Fraction(3)),
        range(1, 5),
        range(5),
        range(5),
        (0, 3, 10**6),
    ):
        fields = ((0, False), (parameter, False), (0, True))
        weights = (vacuum_weight, resonant_weight, saturated_weight)
        initial = [quartet(strength, *field) for field in fields]
        vacuum = sum(weight * quartet(Fraction(0), *field)[0] for weight, field in zip(weights, fields))
        partition = sum(weight * value for weight, (value, _) in zip(weights, initial))
        later = sum(
            weight * quartet(factor * strength, *field)[0] for weight, field in zip(weights, fields)
        )
        forward = later / partition
        assert 1 <= forward < factor**2
        assert partition / vacuum == (factor**2 - 1) / (factor**2 - forward)
        for threshold in (Fraction(1, 100), Fraction(1, 4), initial[1][1]):
            good = sum(
                weight * value
                for weight, (value, squared) in zip(weights, initial)
                if squared > threshold
            )
            if threshold < 1:
                assert good / partition >= 1 - (forward - 1) / ((factor**2 - 1) * (1 - threshold))
                checks += 1
        checks += 2
    return checks


if __name__ == "__main__":
    print(f"PASS {check_field_laws() + check_mixed_laws()} exact checks")
