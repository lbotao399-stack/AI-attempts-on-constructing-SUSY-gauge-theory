"""Exact anisotropic angular-forest witnesses for the physical Wilson measure."""

from fractions import Fraction
from math import factorial


def certify(weights, coupling, threshold):
    order = 16
    coefficients = [Fraction(1)] + [Fraction(0)] * order
    for weight in weights:
        coefficients = [
            sum(coefficients[j - k] * Fraction(weight**(2 * k), factorial(k)**2)
                for k in range(j + 1))
            for j in range(order + 1)
        ]
    degree = 2 * sum(weights)
    walk_sum = sum(Fraction(factorial(2 * j), 2 * j * degree**(2 * j))
                   * coefficients[j] for j in range(1, order + 1))
    assert 2 * coefficients[1] == 2 * sum(w**2 for w in weights)
    expected_four = (6 * sum(w**4 for w in weights)
                     + 24 * sum(v**2 * w**2 for i, v in enumerate(weights)
                                for w in weights[:i]))
    assert factorial(4) * coefficients[2] == expected_four
    dimensions = len(weights)
    ratio = (1 + 4 * coupling / 3)**(dimensions - 1) * weights[0] / degree
    argument = (ratio - 1) / (ratio + 1)
    assert 0 < argument < 1
    log_lower = 2 * sum(argument**(2 * j + 1) / (2 * j + 1) for j in range(36))
    mean_weight = Fraction(sum(weights), dimensions * weights[1])
    margin = log_lower + walk_sum - 2 * coupling * threshold * mean_weight
    assert margin > Fraction(1, 5000)
    return threshold


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    four = certify([7, 5, 5, 5], Fraction(41, 20), Fraction(4867, 10000))
    three = certify([13, 10, 10], Fraction(27, 10), Fraction(2603, 10000))
    before = Fraction(4803, 10000)
    endpoint = Fraction(12, 25)
    assert (four - endpoint) / (before - endpoint) == Fraction(67, 3)
    assert 2 * (four - endpoint) / 3 == Fraction(67, 15000)
    assert 2 * (four + endpoint) / 3 == Fraction(9667, 15000)
    print(f"Strict angular rates for {four}, {three}; each margin exceeds 1/5000.")
