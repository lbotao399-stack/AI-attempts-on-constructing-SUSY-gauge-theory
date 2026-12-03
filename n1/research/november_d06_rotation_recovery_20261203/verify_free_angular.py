"""Check Fourier differential constants for the separated massless Wilson jet."""

from fractions import Fraction as Q
from math import factorial


def derivative_of_power(power, order):
    factor = 1
    for k in range(order):
        factor *= power - k
    return factor


def axis_derivative(kind, x_order, y_order):
    """At x=1, y=0 from log sqrt(x²+y²) or 1/(x²+y²)."""
    if y_order % 2 == 1:
        return 0
    j = y_order // 2
    if kind == "log" and j == 0:
        assert x_order > 0
        return (-1) ** (x_order - 1) * factorial(x_order - 1)
    if kind == "log":
        coefficient = Q((-1) ** (j + 1), 2 * j)
        exponent = -2 * j
    elif kind == "inverse":
        coefficient = (-1) ** j
        exponent = -2 * (j + 1)
    else:
        raise ValueError(kind)
    return coefficient * factorial(y_order) * derivative_of_power(exponent, x_order)


def angular_polynomial(x, y):
    return (Q(-x**3 + 3*x*y**2, 2), Q(3*x**2*y - y**3, 2))


def massless_clifford_vector(x, y):
    h1, h2 = angular_polynomial(x, y)
    dot = x*h1 + y*h2
    square = x*x + y*y
    return ((2*dot*x - square*h1) / square**2,
            (2*dot*y - square*h2) / square**2)


if __name__ == "__main__":
    assert massless_clifford_vector(1, 0) == (-Q(1, 2), 0)
    assert massless_clifford_vector(0, 1) == (0, -Q(1, 2))
    assert massless_clifford_vector(1, 1) == (Q(1, 2), Q(1, 2))
    log_jet = -Q(1, 2) * (
        axis_derivative("log", 5, 0) + axis_derivative("log", 1, 4)
        - 6 * axis_derivative("log", 3, 2))
    inverse_jet = Q(1, 2) * (
        -axis_derivative("inverse", 3, 0) + 3 * axis_derivative("inverse", 1, 2))
    # Coefficients after extracting pi^{-2} from H and G, respectively.
    spin = -Q(1, 3) * (-Q(1, 8)) * log_jet - Q(1, 6)*Q(1, 4)*inverse_jet
    cubic = 3 * Q(1, 2)**2 * spin
    assert (log_jet, inverse_jet, spin, cubic) == (-96, 24, -5, -Q(15, 4))
    print("45-degree angular jet at unit separation: log -96, inverse square 24")
    print("spin coefficient -5/pi^2; polarized cubic coefficient -15/(4*pi^6)")
