"""Exact native-axis covariance test; no numerical momentum truncation.

Run with Python and SymPy. The analytic link-to-continuum derivation and the
scope of the positive-transfer test are in native_transfer.md.
"""

from itertools import permutations
from sympy import Rational, expand, simplify, symbols

x, m2, m4, m6, tau = symbols("x m2 m4 m6 tau", real=True)


def truncate(value):
    value = expand(value)
    return sum(value.coeff(x, degree) * x**degree for degree in range(4))


def multiply(left, right):
    return truncate(left * right)


def power(value, exponent):
    result = 1
    for _ in range(exponent):
        result = multiply(result, value)
    return result


def inverse(value):
    value = expand(value)
    assert value.coeff(x, 0) == 1
    coefficients = [1]
    for degree in range(1, 4):
        coefficients.append(-expand(sum(
            value.coeff(x, offset) * coefficients[degree - offset]
            for offset in range(1, degree + 1)
        )))
    return sum(coefficient * x**degree
               for degree, coefficient in enumerate(coefficients))


# Exactly half of the 24 coordinate-order paths take the time run first.
orders = list(permutations(range(4)))
assert len(orders) == 24
assert sum(order.index(0) < order.index(1) for order in orders) == 12

# k^2 = 4 asin(sqrt(x)/2)^2. These are its exact Taylor coefficients.
k_squared = x + x**2 / 12 + x**3 / 90 + x**4 / 560
ratio = inverse(expand(k_squared / x))
beta = truncate(1 - m2 * k_squared / 2
                + m4 * k_squared**2 / 24
                - m6 * k_squared**3 / 720)
filter_factor = truncate(3 - 2 * power(ratio, 2))
hessian_over_x = truncate(
    multiply(multiply(power(ratio, 10), power(filter_factor, 2)),
             power(beta, 2)) + tau * x**2
)
x_times_covariance = inverse(hessian_over_x)
assert truncate(multiply(hessian_over_x, x_times_covariance)) == 1

constant = x_times_covariance.coeff(x, 1)
linear = x_times_covariance.coeff(x, 2)
quadratic = x_times_covariance.coeff(x, 3)
assert simplify(constant - (m2 + Rational(1, 6))) == 0
assert simplify(linear - (
    Rational(47, 240) + m2 / 4 + 3 * m2**2 / 4 - m4 / 12 - tau
)) == 0
assert simplify(quadratic - (
    Rational(11, 630) + 53 * m2 / 240 + m2**2 / 4 + m2**3 / 2
    - m2 * m4 / 8 - m4 / 36 + m6 / 360 - (2 * m2 + Rational(1, 3)) * tau
)) == 0

eliminated = expand(quadratic - 2 * (m2 + Rational(1, 6)) * linear)
assert simplify(eliminated - (
    -Rational(241, 5040) - 61 * m2 / 240 - m2**2 / 2 - m2**3
    + m2 * m4 / 24 + m6 / 360
)) == 0

# beta is an even probability density supported in [-1/8, 1/8].
# m2 <= 1/64, m4 <= 1/64^2 and m6 <= 1/64^3.
moment_bound = Rational(1, 64)
uniform_upper = -Rational(241, 5040) + moment_bound**3 / 24 + moment_bound**3 / 360
assert uniform_upper == -Rational(394853, 8257536)
assert uniform_upper < 0

native_quadratic_upper = (-Rational(199, 630) + moment_bound**2 / 4
                          + moment_bound**3 / 2 + moment_bound**3 / 360)
assert native_quadratic_upper == -Rational(69541679, 220200960)
assert native_quadratic_upper < 0

print("24 coordinate orders: 12 time-first and 12 transverse-first")
print("Exact analytic inverse through covariance degree 2: passed")
print("c1 =", linear)
print("c2 =", quadratic)
print("c2 - 2(m2 + 1/6)c1 =", eliminated)
print("Uniform upper bound =", uniform_upper, "< 0")
print("Native coefficient tau=1: c2 <=", native_quadratic_upper, "< 0")
print("No stabilizer coefficient satisfies both positive-transfer moment signs.")
