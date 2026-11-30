"""Rational margins for 32 adjacent parallel Wilson bonds and the tangent entropy."""

from fractions import Fraction
from math import factorial


def certify(weights, coupling, threshold):
    count = 32
    orders = 16
    degree = 2 * sum(weights)
    returns = [Fraction(1)] + [Fraction(0)] * orders
    for w in weights:
        returns = [sum(returns[j - k] * Fraction(w**(2*k), factorial(k)**2)
                       for k in range(j + 1)) for j in range(orders + 1)]
    walk_sum = sum(Fraction(factorial(2*j), 2*j*degree**(2*j)) * returns[j]
                   for j in range(1, orders + 1))
    p = len(weights)
    lower_sum = Fraction(0)
    precision = Fraction(6)
    det_prev, det_current = 1, 6
    unit = 1 << 50
    for j in range(1, count + 1):
        assert precision == Fraction(det_current, det_prev)
        ratio = (1 + 8 * coupling / precision)**(p - 1) * weights[0] / degree
        z = (ratio - 1) / (ratio + 1)
        assert 0 < z < 1
        log_lower = 2 * sum(z**(2*k + 1) / (2*k + 1) for k in range(36))
        lower_sum += Fraction((log_lower * unit).__floor__(), unit)
        precision = 6 - 1 / precision
        det_prev, det_current = det_current, 6 * det_current - det_prev
    mean_weight = Fraction(sum(weights), p * weights[1])
    margin = lower_sum / count + walk_sum - 2 * coupling * threshold * mean_weight
    assert margin > Fraction(1, 5000)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    u = Fraction(1251, 2500)
    certify([7, 5, 5, 5], Fraction(41, 20), u)
    certify([13, 10, 10], Fraction(27, 10), Fraction(2677, 10000))
    assert u - Fraction(12, 25) == Fraction(51, 2500)
    assert 2 * (u - Fraction(12, 25)) / 3 == Fraction(17, 1250)
    assert 2 * (u + Fraction(12, 25)) / 3 == Fraction(817, 1250)
    print("Both 32-bond rates have rational margin above 1/5000.")
