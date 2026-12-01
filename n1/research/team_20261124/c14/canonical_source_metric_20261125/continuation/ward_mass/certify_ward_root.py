"""Exact compact-Haar certificates for the finite Ward quotient.

No physical Wilson-lattice certificate is bundled. Inputs must be the complete
six unnormalized Ward integrand polynomials in the original conventions.
All arithmetic in the certificate engine is rational.

The beta continuation uses the FIXED common multiplier
exp(beta_center * upper_energy) on every physical amplitude throughout the
coupling interval. It never replaces this by exp(beta * upper_energy).
Inputs are certified real rational scalar polynomials; this engine does not
compile Wilson spinor channels or silently remove imaginary coefficients.
"""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction as Q
from math import comb, factorial
from typing import Mapping

GaugePolynomial = dict[tuple[int, ...], Q]
MassIntegrand = dict[int, GaugePolynomial]


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __post_init__(self):
        if self.lo > self.hi:
            raise ValueError("Reversed interval")

    @staticmethod
    def point(value):
        value = Q(value)
        return Interval(value, value)

    def __add__(self, other):
        other = as_interval(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-as_interval(other))

    def __rsub__(self, other):
        return as_interval(other) + (-self)

    def __mul__(self, other):
        other = as_interval(other)
        values = (self.lo * other.lo, self.lo * other.hi,
                  self.hi * other.lo, self.hi * other.hi)
        return Interval(min(values), max(values))

    __rmul__ = __mul__

    def absmax(self):
        return max(abs(self.lo), abs(self.hi))

    def reciprocal(self):
        if self.lo <= 0 <= self.hi:
            raise ZeroDivisionError("Interval contains zero")
        return Interval(1 / self.hi, 1 / self.lo)


def as_interval(value):
    return value if isinstance(value, Interval) else Interval.point(value)


@dataclass(frozen=True)
class Tracked:
    """Base enclosure, enlarged box, and a Lipschitz bound per unit drift.

    Primitive coefficient drift is at most drift * coefficient_bound.
    The enlarged box allows 0 <= drift <= 1. Derived lip constants hold
    throughout that enlarged box.
    """
    base: Interval
    wide: Interval
    lip: Q

    @staticmethod
    def point(value):
        point = Interval.point(value)
        return Tracked(point, point, Q(0))

    @staticmethod
    def coefficient(center, error, coefficient_bound):
        center, error, coefficient_bound = map(Q, (center, error, coefficient_bound))
        base = Interval(center - error, center + error)
        wide = Interval(base.lo - coefficient_bound, base.hi + coefficient_bound)
        return Tracked(base, wide, coefficient_bound)

    def __add__(self, other):
        other = as_tracked(other)
        return Tracked(self.base + other.base, self.wide + other.wide,
                       self.lip + other.lip)

    __radd__ = __add__

    def __neg__(self):
        return Tracked(-self.base, -self.wide, self.lip)

    def __sub__(self, other):
        return self + (-as_tracked(other))

    def __rsub__(self, other):
        return as_tracked(other) + (-self)

    def __mul__(self, other):
        other = as_tracked(other)
        return Tracked(
            self.base * other.base,
            self.wide * other.wide,
            self.wide.absmax() * other.lip + other.wide.absmax() * self.lip,
        )

    __rmul__ = __mul__


def as_tracked(value):
    return value if isinstance(value, Tracked) else Tracked.point(value)


def gauge_add(left: GaugePolynomial, right: GaugePolynomial) -> GaugePolynomial:
    result = dict(left)
    for powers, coefficient in right.items():
        result[powers] = result.get(powers, Q(0)) + coefficient
        if not result[powers]:
            del result[powers]
    return result


def gauge_scale(poly: GaugePolynomial, scale) -> GaugePolynomial:
    scale = Q(scale)
    return {powers: scale * value for powers, value in poly.items() if scale * value}


def gauge_multiply(left: GaugePolynomial, right: GaugePolynomial) -> GaugePolynomial:
    result: GaugePolynomial = {}
    for left_powers, left_value in left.items():
        for right_powers, right_value in right.items():
            if len(left_powers) != len(right_powers):
                raise ValueError("Different compact gauge domains")
            powers = tuple(a + b for a, b in zip(left_powers, right_powers))
            result[powers] = result.get(powers, Q(0)) + left_value * right_value
    return {powers: value for powers, value in result.items() if value}


def haar_monomial(powers: tuple[int, ...]) -> Q:
    """Product of exact normalized SU(2) Haar moments on complete S^3 factors."""
    if len(powers) % 4:
        raise ValueError("Four real quaternion coordinates per SU(2) link")
    answer = Q(1)
    for first in range(0, len(powers), 4):
        block = powers[first:first + 4]
        if any(power < 0 for power in block):
            raise ValueError("Polynomial powers must be nonnegative")
        if any(power % 2 for power in block):
            return Q(0)
        half = tuple(power // 2 for power in block)
        value = Q(1, factorial(1 + sum(half)))
        for power in half:
            value *= Q(factorial(2 * power), 4**power * factorial(power))
        answer *= value
    return answer


def haar_integral(poly: GaugePolynomial) -> Q:
    return sum((coefficient * haar_monomial(powers)
                for powers, coefficient in poly.items()), Q(0))


def coefficient_bound(poly: GaugePolynomial) -> Q:
    return sum((abs(coefficient) for coefficient in poly.values()), Q(0))


def exponential_tail(bound, order: int) -> Q:
    bound = Q(bound)
    if bound < 0 or order < 0 or order + 2 <= bound:
        raise ValueError("Need nonnegative bound and order + 2 > bound")
    return (bound**(order + 1) / factorial(order + 1)
            / (1 - bound / (order + 2)))


def exponential_upper(bound, order: int) -> Q:
    bound = Q(bound)
    return (sum((bound**degree / factorial(degree)
                 for degree in range(order + 1)), Q(0))
            + exponential_tail(bound, order))


def shifted_weight(energy: GaugePolynomial, upper_energy, beta, order: int):
    """Truncate exp(beta * (upper_energy - energy)); remove only its scalar factor."""
    if not energy:
        raise ValueError("Specify the quaternion dimension in a nonempty energy")
    dimensions = len(next(iter(energy)))
    one = {(0,) * dimensions: Q(1)}
    shifted = gauge_add(gauge_scale(one, upper_energy), gauge_scale(energy, -1))
    term = one
    result = one
    for degree in range(1, order + 1):
        term = gauge_scale(gauge_multiply(term, shifted), Q(beta) / degree)
        result = gauge_add(result, term)
    return result


def integrate_mass_polynomial(integrand: MassIntegrand, weight: GaugePolynomial,
                              tail: Q):
    if not integrand:
        return [Tracked.point(0)]
    result = []
    for degree in range(max(integrand) + 1):
        coefficient = integrand.get(degree, {})
        bound = coefficient_bound(coefficient)
        center = haar_integral(gauge_multiply(coefficient, weight))
        result.append(Tracked.coefficient(center, bound * tail, bound))
    return result


def mass_derivative_error(integrand: MassIntegrand, tail, order: int,
                          absolute_mass_bound) -> Q:
    absolute_mass_bound, tail = Q(absolute_mass_bound), Q(tail)
    return tail * sum(
        (Q(factorial(degree), factorial(degree - order))
         * absolute_mass_bound**(degree - order)
         * coefficient_bound(coefficient)
         for degree, coefficient in integrand.items() if degree >= order), Q(0)
    )


def polynomial_add(left, right):
    result = [Tracked.point(0) for _ in range(max(len(left), len(right)))]
    for index, value in enumerate(left):
        result[index] = result[index] + value
    for index, value in enumerate(right):
        result[index] = result[index] + value
    return result


def polynomial_scale(poly, scale):
    return [value * scale for value in poly]


def polynomial_subtract(left, right):
    return polynomial_add(left, polynomial_scale(right, -1))


def polynomial_multiply(left, right):
    result = [Tracked.point(0) for _ in range(len(left) + len(right) - 1)]
    for i, left_value in enumerate(left):
        for j, right_value in enumerate(right):
            result[i + j] = result[i + j] + left_value * right_value
    return result


def polynomial_derivative(poly):
    return [degree * value for degree, value in enumerate(poly) if degree] or [
        Tracked.point(0)
    ]


def polynomial_value(poly, mass):
    result = Tracked.point(0)
    for value in reversed(poly):
        result = result * mass + value
    return result


def bernstein_coefficients(poly, mass_lower, mass_upper):
    """Exact basis conversion, with interval arithmetic and no sampling."""
    mass_lower, mass_upper = Q(mass_lower), Q(mass_upper)
    if mass_lower >= mass_upper:
        raise ValueError("Need a nonempty mass interval")
    degree = len(poly) - 1
    power_coefficients = []
    for j in range(degree + 1):
        value = Tracked.point(0)
        for k in range(j, degree + 1):
            value = value + poly[k] * (
                comb(k, j) * mass_lower**(k - j)
                * (mass_upper - mass_lower)**j
            )
        power_coefficients.append(value)
    result = []
    for k in range(degree + 1):
        value = Tracked.point(0)
        for j in range(k + 1):
            value = value + power_coefficients[j] * Q(comb(k, j), comb(degree, j))
        result.append(value)
    return result


def ward_polynomials(amplitudes: Mapping[str, list[Tracked]], slope_floor=Q(1, 2)):
    s1, s2 = amplitudes["s1"], amplitudes["s2"]
    t1, t2 = amplitudes["tau1"], amplitudes["tau2"]
    c1, c2 = amplitudes["c1"], amplitudes["c2"]
    determinant = polynomial_subtract(polynomial_multiply(c1, t2),
                                      polynomial_multiply(c2, t1))
    numerator = polynomial_subtract(polynomial_multiply(s2, t1),
                                    polynomial_multiply(s1, t2))
    response = polynomial_subtract(
        polynomial_subtract(
            polynomial_multiply(polynomial_derivative(numerator), determinant),
            polynomial_multiply(numerator, polynomial_derivative(determinant))),
        polynomial_scale(polynomial_multiply(determinant, determinant), slope_floor))
    return numerator, determinant, response


def dyadic_not_exceeding(value: Q) -> Q:
    if value <= 0:
        raise ValueError("Need positive value")
    answer = Q(1)
    while answer > value:
        answer /= 2
    return answer


def certify_root(amplitudes, mass_lower, mass_upper, beta, upper_energy,
                 exponential_bound, slope_floor=Q(1, 2), subdivision_depth=0,
                 beta_floor=Q(0)):
    """Return a finite sufficient certificate or raise ValueError.

    The certificate checks the full interval determinant and response, not only
    the root endpoint signs. Its beta radius preserves every certified sign.
    exponential_bound must bound exp(beta_center * upper_energy). Continued
    amplitudes retain that fixed center multiplier, so their derivative in the
    varying beta is bounded by upper_energy * exponential_bound times the
    original coefficient bound. The enlarged coefficient boxes are fixed before
    the radius is selected.
    """
    mass_lower, mass_upper, beta = map(Q, (mass_lower, mass_upper, beta))
    beta_floor = Q(beta_floor)
    if beta <= max(Q(0), beta_floor) or slope_floor <= 0:
        raise ValueError("Beta must exceed the inherited floor; positive slope required")
    numerator, determinant, response = ward_polynomials(amplitudes, slope_floor)
    left_det = polynomial_value(determinant, mass_lower).base
    orientation = 1 if left_det.lo > 0 else -1 if left_det.hi < 0 else 0
    if not orientation:
        raise ValueError("Uncertified determinant sign")

    tests = []
    determinant_tests = []
    response_tests = []
    count = 2**subdivision_depth
    for cell in range(count):
        left = mass_lower + (mass_upper - mass_lower) * Q(cell, count)
        right = mass_lower + (mass_upper - mass_lower) * Q(cell + 1, count)
        current_determinant = [
            orientation * value
            for value in bernstein_coefficients(determinant, left, right)]
        current_response = bernstein_coefficients(response, left, right)
        determinant_tests += current_determinant
        response_tests += current_response
        tests += current_determinant + current_response

    endpoints = [-orientation * polynomial_value(numerator, mass_lower),
                 orientation * polynomial_value(numerator, mass_upper)]
    tests += endpoints
    if any(test.base.lo <= 0 for test in tests):
        raise ValueError("An endpoint or full-interval Bernstein condition failed")

    drift_radius = min(
        [Q(1)] + [test.base.lo / (2 * test.lip)
                  for test in tests if test.lip > 0])
    beta_radius = dyadic_not_exceeding(min(
        beta / 2, (beta - beta_floor) / 2,
        drift_radius / (Q(upper_energy) * Q(exponential_bound))))
    actual_drift = Q(upper_energy) * Q(exponential_bound) * beta_radius
    assert actual_drift <= 1
    assert all(test.base.lo - actual_drift * test.lip >= test.base.lo / 2
               for test in tests)

    return {
        "numerator": numerator,
        "determinant": determinant,
        "response": response,
        "determinant_orientation": orientation,
        "mass_lower": mass_lower,
        "mass_upper": mass_upper,
        "beta": beta,
        "beta_floor": beta_floor,
        "beta_radius": beta_radius,
        "slope_floor": Q(slope_floor),
        "determinant_lower": min(t.base.lo for t in determinant_tests),
        "response_polynomial_lower": min(t.base.lo for t in response_tests),
        "endpoint_numerator_margins": [t.base.lo for t in endpoints],
        "tests": len(tests),
        "subdivision_depth": subdivision_depth,
        "minimum_continued_margin": min(
            t.base.lo - actual_drift * t.lip for t in tests),
    }


def isolate_center_root(certificate, iterations=24):
    lower, upper = certificate["mass_lower"], certificate["mass_upper"]
    orientation = certificate["determinant_orientation"]
    numerator = certificate["numerator"]
    for _ in range(iterations):
        middle = (lower + upper) / 2
        value = orientation * polynomial_value(numerator, middle)
        if value.base.hi < 0:
            lower = middle
        elif value.base.lo > 0:
            upper = middle
        else:
            break
    return lower, upper
