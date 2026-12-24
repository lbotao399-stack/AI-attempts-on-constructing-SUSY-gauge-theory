"""Exact finite checks of the terminal and angular weight algebra."""

from fractions import Fraction
from itertools import product
from math import comb, prod


def coefficients(gaps):
    values = [Fraction(1)]
    for gap in gaps:
        expanded = [Fraction(0)] * (len(values) + 1)
        for degree, value in enumerate(values):
            expanded[degree] += gap * value
            expanded[degree + 1] += (1 - gap) * value
        values = expanded
    return values


def evaluate(values, strength):
    return sum(value * strength ** (2 * degree) for degree, value in enumerate(values))


def check_quartets():
    strengths = [Fraction(0), Fraction(1, 7), Fraction(1), Fraction(2), Fraction(15, 2)]
    gaps = [Fraction(0), Fraction(1, 19), Fraction(1, 2), Fraction(18, 19), Fraction(1)]
    cases = 0
    for quartets in product(gaps, repeat=4):
        values = coefficients(quartets)
        saturated = quartets.count(0)
        assert all(value == 0 for value in values[:saturated])
        assert values[saturated] > 0
        assert sum(values) == 1
        assert values[0] == prod(quartets)
        for strength in strengths:
            factors = [gap + strength**2 * (1 - gap) for gap in quartets]
            assert evaluate(values, strength) == prod(factors)
            cases += 1
    return cases


def check_common_site():
    vacuum_units = [Fraction(1), Fraction(7, 3), Fraction(1), Fraction(1, 10**30)]
    quartets = [(1, 1, 1), (0, 1, 1), (0, 0, 1), (0, 0, 0)]
    polynomials = [coefficients(gaps) for gaps in quartets]
    haar_arc = Fraction(1, 3)
    threshold = Fraction(1, 10**24)
    roots = range(120)
    rho = Fraction(1, 34)

    def mass(weights, root=None):
        return sum(
            weight * scale * (
                1 if root is None or state == 3 or root % 40 == 11 * state else haar_arc
            )
            for state, (weight, scale) in enumerate(zip(weights, vacuum_units))
        )

    def check_two_list(polynomial, source_degree):
        t = rho / (1 - rho)
        marked = [
            sum(value * comb(source_degree - 2 * degree, count - 2 * degree)
                * t**count / rho ** (2 * degree)
                for degree, value in enumerate(polynomial) if 2 * degree <= count)
            for count in range(source_degree + 1)
        ]
        total = sum(marked)
        assert total == (1 + t) ** source_degree * evaluate(polynomial, 1)
        forward = (1 + 2 * t) ** source_degree * evaluate(
            polynomial, 2 * t / ((1 + 2 * t) * rho)
        )
        second = sum(
            (2**first - 1) * (2**second - 1) * left * right
            for first, left in enumerate(marked) for second, right in enumerate(marked)
        ) / total**2
        assert second == (forward / total - 1) ** 2
        assert 1 <= forward / total <= 2**source_degree
        return second / (2**source_degree - 1) ** 2

    weights = list(zip(*polynomials))
    weights.append(tuple(check_two_list(polynomial, 12) for polynomial in polynomials))
    kept = [weight for weight in weights if mass(weight) >= threshold]

    def error(root):
        return sum(abs(mass(weight, root) / mass(weight) - haar_arc) for weight in kept)

    root = min(roots, key=error)
    assert error(root) <= sum(map(error, roots)) / len(roots)
    assert mass(weights[3], root) == vacuum_units[3]
    additive = 4 * threshold * rho**-6
    strengths = [Fraction(index, 7) for index in range(238)]
    for strength in strengths:
        values = [evaluate(polynomial, strength) for polynomial in polynomials]
        counts = [evaluate([degree * value for degree, value in enumerate(polynomial)], strength)
                  for polynomial in polynomials]
        assert mass(values) >= 1
        assert abs(mass(values, root) - haar_arc * mass(values)) <= error(root) * mass(values) + additive
        assert abs(mass(counts, root) - haar_arc * mass(counts)) <= (
            error(root) * mass(counts) + 3 * additive
        )
    return len(strengths)


def check_variance():
    weights = [Fraction(index, 36) for index in range(1, 9)]
    values = list(map(Fraction, ["0", "1/8", "1/3", "1/2", "1/4", "1/5", "2/3", "1"]))
    mean = sum(weight * value for weight, value in zip(weights, values))

    def conditional(group_size):
        averages = []
        for start in range(0, len(values), group_size):
            group = range(start, start + group_size)
            average = sum(weights[i] * values[i] for i in group) / sum(weights[i] for i in group)
            averages.extend([average] * group_size)
        return averages

    def loss(first, second):
        return sum(weight * (left - right) ** 2 for weight, left, right in zip(weights, first, second))

    fine, coarse, constant = conditional(2), conditional(4), [mean] * len(values)
    assert loss(fine, coarse) > 0
    assert loss(values, constant) == loss(values, fine) + loss(fine, coarse) + loss(coarse, constant)
    variation = sum(weight * abs(value / mean - 1) for weight, value in zip(weights, coarse)) / 2
    absolute = sum(weight * abs(value - mean) for weight, value in zip(weights, coarse))
    assert absolute == 2 * mean * variation
    assert loss(coarse, constant) <= absolute


if __name__ == "__main__":
    print(f"{check_quartets()} exact quartet evaluations")
    print(f"{check_common_site()} exact common-site strengths and four physical two-list cases")
    check_variance()
    print("Exact conditional-density and three-term variance checks passed")
