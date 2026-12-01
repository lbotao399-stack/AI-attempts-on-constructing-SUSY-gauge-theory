"""Certified nonconstant one-loop remainder in the existing SYM conventions.

The background is A_j=h*T_j for j=1,2,3 and A_4=0 on a torus of side L.
Only nonzero Fourier modes are integrated. Gauge, complex ghost and
four-component squared Majorana weights are 1/2, -1, -1/4.

The program removes the exact quartic Taylor term, -9*h^4/(p^2)^2,
from each combined logarithm. This computes a finite higher-order
remainder; it does not choose a new finite gauge-coupling counterterm.

All interval endpoints and certificate decisions are rational. The
interval class rounds OUTWARD to a common dyadic grid after every
operation. No floating-point spectra or numerical quadrature are used.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import factorial

from sympy import (
    I as imaginary, Matrix, Poly, Rational, expand, eye, factor, kronecker_product,
    log, series, simplify, symbols, zeros,
)
from sympy.physics.matrices import msigma


class Interval:
    """Closed rational interval with exact outward dyadic rounding."""

    scale = 2 ** 100

    def __init__(self, lower, upper=None):
        lower = Fraction(lower)
        upper = lower if upper is None else Fraction(upper)
        assert lower <= upper
        self.lower = Fraction((lower.numerator * self.scale) // lower.denominator, self.scale)
        self.upper = Fraction(-((-upper.numerator * self.scale) // upper.denominator), self.scale)

    @staticmethod
    def convert(value):
        return value if isinstance(value, Interval) else Interval(value)

    def __add__(self, other):
        other = self.convert(other)
        return Interval(self.lower + other.lower, self.upper + other.upper)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.upper, -self.lower)

    def __sub__(self, other):
        return self + (-self.convert(other))

    def __rsub__(self, other):
        return self.convert(other) + (-self)

    def __mul__(self, other):
        other = self.convert(other)
        choices = (
            self.lower * other.lower, self.lower * other.upper,
            self.upper * other.lower, self.upper * other.upper,
        )
        return Interval(min(choices), max(choices))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.convert(other)
        assert other.lower * other.upper > 0, "Division interval contains zero"
        return self * Interval(1 / other.upper, 1 / other.lower)

    def __rtruediv__(self, other):
        return self.convert(other) / self

    def __pow__(self, power):
        assert isinstance(power, int) and power >= 0
        if power == 0:
            return Interval(1)
        if power % 2:
            return Interval(self.lower ** power, self.upper ** power)
        choices = (self.lower ** power, self.upper ** power)
        lower = 0 if self.lower <= 0 <= self.upper else min(choices)
        return Interval(lower, max(choices))

    def absolute_upper(self):
        return max(abs(self.lower), abs(self.upper))


def polynomial_coefficients(z):
    """Seven exact factors: three in the numerator, four in denominator."""
    return [
        [1, -4 * z],
        [1, 8 - 4 * z, 16 - 16 * z, -16 * z],
        [1, 10 - 4 * z, 24 - 8 * z],
        [1, 2],
        [1, 4 - 4 * z, 4],
        [1, 2 - 4 * z, 1],
        [1, 10 - 4 * z, 33 - 16 * z, 40 - 16 * z, 16],
    ]


def polynomial_value(coefficients, x):
    result = Interval(0) if isinstance(x, Interval) else 0
    for coefficient in reversed(coefficients):
        result = result * x + coefficient
    return result


def polynomial_derivatives(coefficients, x):
    return [
        sum((
            coefficient * Fraction(factorial(j), factorial(j - order)) * x ** (j - order)
            for j, coefficient in enumerate(coefficients) if j >= order
        ), Interval(0))
        for order in range(5)
    ]


def fourth_log_derivative(x, z):
    result = Interval(0)
    for index, coefficients in enumerate(polynomial_coefficients(z)):
        value, first, second, third, fourth = polynomial_derivatives(coefficients, x)
        assert value.lower > 0
        term = (
            fourth / value - 4 * third * first / value ** 2
            - 3 * second ** 2 / value ** 2
            + 12 * second * first ** 2 / value ** 3
            - 6 * first ** 4 / value ** 4
        )
        result += term / 2 if index < 3 else -term / 2
    return result


def verify_hessians_and_exact_factors():
    color_axes = [eye(3)[:, j] for j in range(3)]
    adjoint = [Matrix.hstack(*(v.cross(w) for w in color_axes)) for v in color_axes]
    a, b, c = symbols("a b c", real=True)
    ghost = a * eye(3) - 2 * imaginary * b * adjoint[2]
    vector_curvature = 2 * c * sum((kronecker_product(j, j) for j in adjoint), zeros(9))
    spatial_vector = kronecker_product(eye(3), ghost) + vector_curvature
    spin_half = kronecker_product(ghost, eye(2)) - imaginary * c * sum((
        kronecker_product(adjoint[j], msigma(j + 1)) for j in range(3)
    ), zeros(6))
    target_ghost = a * (a - 2 * b) * (a + 2 * b)
    target_vector = (
        (a - 2 * b - 2 * c) * (a + 2 * b - 2 * c)
        * (a ** 2 - 2 * a * b - 4 * c ** 2)
        * (a ** 2 + 2 * a * b - 4 * c ** 2)
        * (a ** 3 + 4 * a ** 2 * c - 4 * a * b ** 2 - 4 * a * c ** 2 - 16 * c ** 3)
    )
    target_spin_half = (
        (a - 2 * b - c) * (a + 2 * b - c)
        * (a ** 2 - 2 * a * b + a * c - 2 * c ** 2)
        * (a ** 2 + 2 * a * b + a * c - 2 * c ** 2)
    )
    assert factor(ghost.det() - target_ghost) == 0
    assert factor(spatial_vector.det() - target_vector) == 0
    assert factor(spin_half.det() - target_spin_half) == 0
    x, z = symbols("x z", real=True)

    def dimensionless_even_polynomial(value):
        value = Poly(expand(value.subs({a: 1 + 2 * x, c: x})), b)
        assert all(power[0] % 2 == 0 for power, coefficient in value.terms())
        return expand(sum(coefficient * (x * z) ** (power[0] // 2)
                          for power, coefficient in value.terms()))

    stored_factors = [sum(coefficient * x ** j for j, coefficient in enumerate(coefficients))
                      for coefficients in polynomial_coefficients(z)]
    assert expand(dimensionless_even_polynomial(target_vector)
                  - stored_factors[0] * stored_factors[1] * stored_factors[2]) == 0
    assert expand(dimensionless_even_polynomial(target_ghost * target_spin_half)
                  - stored_factors[3] * stored_factors[4] * stored_factors[5] * stored_factors[6]) == 0

    gamma = [kronecker_product(msigma(2), msigma(j)) for j in (1, 2, 3)]
    gamma.append(kronecker_product(msigma(1), eye(2)))
    h, r, temporal = symbols("h r temporal", real=True)
    dirac = kronecker_product(eye(3), imaginary * (r * gamma[2] + temporal * gamma[3]))
    dirac += h * sum((kronecker_product(adjoint[j], gamma[j]) for j in range(3)), zeros(12))
    assert dirac.conjugate().T == -dirac
    ghost_physical = ghost.subs({a: r ** 2 + temporal ** 2 + 2 * h ** 2, b: h * r})
    spin_curvature = -h ** 2 * sum((
        kronecker_product(adjoint[k], gamma[i] * gamma[j])
        for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1))
    ), zeros(12))
    assert (dirac.conjugate().T * dirac - kronecker_product(ghost_physical, eye(4))
            - spin_curvature).applyfunc(expand) == zeros(12)
    assert vector_curvature.subs(c, 1).eigenvals() == {-2: 5, 2: 3, 4: 1}
    assert spin_curvature.subs(h, 1).eigenvals() == {-1: 8, 2: 4}

    # Direct lower bounds at |h|/|p|<=1/6; no curvature-gap theorem is assumed.
    assert 1 - Fraction(2, 6) - Fraction(2, 36) == Fraction(11, 18)
    assert 1 - Fraction(2, 6) + Fraction(2, 36) == Fraction(13, 18)
    assert 1 - Fraction(2, 6) == Fraction(2, 3)

    # The mean-zero restriction is essential: five gauge modes vanish at p=0.
    at_zero = spatial_vector.subs({a: 2, b: 0, c: 1})
    assert at_zero.eigenvals() == {0: 5, 4: 3, 6: 1}
    assert (at_zero + 6 * eye(9)).eigenvals() == {6: 5, 10: 3, 12: 1}
    # Actual constant stationary source: 2*h^3+6*(h-v)=0.
    assert expand(2 * h ** 3 + 6 * (h - (h + h ** 3 / 3))) == 0
    constant_vector_determinant = 6 ** 5 * (6 + 4 * h ** 2) ** 3 * (6 + 6 * h ** 2) * (6 + 2 * h ** 2) ** 3
    constant_ghost_determinant = (6 + 2 * h ** 2) ** 3
    constant_dirac_determinant = (4 + h ** 2) ** 4 * (4 + 4 * h ** 2) ** 2
    doubled_relative_factor = (constant_vector_determinant
                               / (constant_ghost_determinant ** 2 * constant_dirac_determinant)
                               / (Rational(6, 4) ** 6))
    target_constant_factor = ((1 + 2 * h ** 2 / 3) ** 3
                              / ((1 + h ** 2 / 3) ** 3 * (1 + h ** 2) * (1 + h ** 2 / 4) ** 4))
    assert simplify(doubled_relative_factor - target_constant_factor) == 0
    print("Exact gauge/ghost/Majorana Hessians, determinants, gaps, and constant stationary source passed.")


def verify_logarithmic_coefficients():
    x, z = symbols("x z", real=True)
    polynomials = [sum(coefficient * x ** j for j, coefficient in enumerate(coefficients))
                   for coefficients in polynomial_coefficients(z)]
    coefficients = []
    for order in range(1, 5):
        value = sum((
            (1 if index < 3 else -1) * series(log(value), x, 0, order + 1).removeO().coeff(x, order) / 2
            for index, value in enumerate(polynomials)
        ), 0)
        coefficients.append(expand(value))
    assert coefficients == [0, -9, 42 - 60 * z, -336 * z ** 2 + 552 * z - Rational(375, 2)]
    # Omitting the Majorana factor fails already at the quadratic field order.
    ghost_polynomial = (1 + 2 * x) * ((1 + 2 * x) ** 2 - 4 * x * z)
    assert expand(series(log(ghost_polynomial), x, 0, 2).removeO().coeff(x, 1)) == 6 - 4 * z
    j = symbols("j", positive=True, integer=True)
    assert expand((2 * j + 1) ** 4 - (2 * j - 1) ** 4) == 64 * j ** 3 + 16 * j
    # Hypercubic symmetry reduces 42-60*z to -3 on any full symmetric shell.
    for cutoff in (1, 2):
        inverse_sixth = Fraction(0)
        angular = Fraction(0)
        for n in product(range(-cutoff, cutoff + 1), repeat=4):
            norm2 = sum(value * value for value in n)
            if norm2:
                inverse_sixth += Fraction(1, norm2 ** 3)
                angular += Fraction(42 * norm2 - 60 * sum(value * value for value in n[:3]), norm2 ** 4)
        assert angular == -3 * inverse_sixth
    print("Combined logarithm coefficients: 0, -9, 42-60*z, -336*z^2+552*z-375/2.")
    print("Failure control: without the Majorana determinant the x coefficient is 6-4*z, not zero.")


def verify_fourth_derivative_certificate():
    # These 8*32 rational rectangles cover 0<=x<=1/36, 0<=z<=1.
    lower, upper = Fraction(0), Fraction(0)
    for i in range(8):
        for j in range(32):
            value = fourth_log_derivative(
                Interval(Fraction(i, 36 * 8), Fraction(i + 1, 36 * 8)),
                Interval(Fraction(j, 32), Fraction(j + 1, 32)),
            )
            assert value.lower >= -24 * 1024 and value.upper <= 24 * 1024
            lower, upper = min(lower, value.lower), max(upper, value.upper)
    print("256 outward-rational interval boxes certify |d^4 Gamma/dx^4| <= 24*1024.")
    print("Thus |Gamma+9*x^2-(42-60*z)*x^3| <= 1024*x^4 on the whole parameter rectangle.")


def arctangent_interval(argument, terms=24):
    argument = Fraction(argument)
    assert 0 < argument < 1 and terms % 2 == 0
    partial = sum((-1) ** j * argument ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    following = argument ** (2 * terms + 1) / (2 * terms + 1)
    return Interval(partial, partial + following)


def pi_interval():
    # tan(4*atan(1/5)-atan(1/239))=1, with that angle in (0,pi/2).
    twice = 2 * Fraction(1, 5) / (1 - Fraction(1, 25))
    four_times = 2 * twice / (1 - twice ** 2)
    assert (four_times - Fraction(1, 239)) / (1 + four_times * Fraction(1, 239)) == 1
    value = 16 * arctangent_interval(Fraction(1, 5)) - 4 * arctangent_interval(Fraction(1, 239))
    assert value.lower > 3 and value.upper < Fraction(22, 7)
    return value


def log_interval(value):
    value = Interval.convert(value)
    assert value.lower > 0
    y = (value - 1) / (value + 1)
    absolute = y.absolute_upper()
    assert absolute < 1
    result = Interval(0)
    for terms in range(1, 1025):
        result += 2 * y ** (2 * terms - 1) / (2 * terms - 1)
        error = 2 * absolute ** (2 * terms + 1) / ((2 * terms + 1) * (1 - absolute ** 2))
        if error < Fraction(1, 2 ** 94):
            return result + Interval(-error, error)
    raise AssertionError("Logarithm enclosure failed to reach its rational tolerance")


def mode_remainder(norm_squared, spatial_norm_squared, amplitude_times_period, pi):
    x = Fraction(amplitude_times_period) ** 2 / (4 * pi ** 2 * norm_squared)
    z = Fraction(spatial_norm_squared, norm_squared)
    values = [polynomial_value(coefficients, x) for coefficients in polynomial_coefficients(z)]
    ratio = values[0] * values[1] * values[2] / (values[3] * values[4] * values[5] * values[6])
    return log_interval(ratio) / 2 + 9 * x ** 2


def tail_bound(amplitude_times_period, cutoff, pi):
    amplitude_times_period = abs(Fraction(amplitude_times_period))
    assert amplitude_times_period <= 1 and isinstance(cutoff, int) and cutoff >= 1
    sixth_sum = Fraction(32, cutoff ** 2) + Fraction(4, cutoff ** 4)
    eighth_sum = Fraction(16, cutoff ** 4) + Fraction(8, 3 * cutoff ** 6)
    leading = 3 * amplitude_times_period ** 6 * sixth_sum / (2 * pi) ** 6
    remainder = 1024 * amplitude_times_period ** 8 * eighth_sum / (2 * pi) ** 8
    return leading.upper, remainder.upper


def decimal_enclosure(interval, digits=15):
    scale = 10 ** digits
    lower = (interval.lower.numerator * scale) // interval.lower.denominator
    upper = -((-interval.upper.numerator * scale) // interval.upper.denominator)
    return Fraction(lower, scale), Fraction(upper, scale)


def verify_certified_nonconstant_benchmark():
    amplitude_times_period = Fraction(1, 2)
    cutoff = 8
    pi = pi_interval()
    spatial_counts = Counter(sum(n * n for n in xyz)
                             for xyz in product(range(-cutoff, cutoff + 1), repeat=3))
    partial = Interval(0)
    counted = 0
    for spatial_norm_squared, multiplicity in spatial_counts.items():
        for temporal in range(cutoff + 1):
            norm_squared = spatial_norm_squared + temporal ** 2
            if not norm_squared:
                continue
            weight = multiplicity * (1 if temporal == 0 else 2)
            partial += weight * mode_remainder(norm_squared, spatial_norm_squared,
                                               amplitude_times_period, pi)
            counted += weight
    assert counted == (2 * cutoff + 1) ** 4 - 1
    leading_tail, eighth_tail = tail_bound(amplitude_times_period, cutoff, pi)
    absolute_tail = leading_tail + eighth_tail
    # The omitted sixth-order term is nonpositive on the symmetric tail.
    complete = partial + Interval(-absolute_tail, eighth_tail)
    assert absolute_tail < Fraction(1, 10 ** 6)
    assert absolute_tail / (1 - absolute_tail) < Fraction(1, 999999)
    assert complete.upper < 0
    assert partial.upper - partial.lower < Fraction(1, 10 ** 20)
    print("Certified benchmark: |h|*L=1/2, Fourier box |n_mu|<=8, all 83520 nonzero modes.")
    print("  Quartic-subtracted partial logarithm interval:", decimal_enclosure(partial))
    print("  Infinite-mode logarithm interval:", decimal_enclosure(complete))
    print("  Absolute omitted-mode error <=", decimal_enclosure(Interval(0, absolute_tail))[1])
    print("  The infinite-mode higher-order correction is strictly negative.")
    print("  Exponentiating changes the corresponding positive factor by relative error < 1/999999.")


if __name__ == "__main__":
    verify_hessians_and_exact_factors()
    verify_logarithmic_coefficients()
    verify_fourth_derivative_certificate()
    verify_certified_nonconstant_benchmark()
    print("All nonconstant one-loop certificates passed. No full interacting gauge-ensemble or QME limit is inferred.")
