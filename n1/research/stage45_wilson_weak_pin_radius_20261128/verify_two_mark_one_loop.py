"""Exact finite checks of the two-mark identities and one-loop Wick algebra."""

from fractions import Fraction as F
from itertools import product


def product_to_degree_two(factors):
    result = [F(1), F(0), F(0)]
    for series in factors:
        result = [
            sum(result[j] * series[k - j] for j in range(k + 1))
            for k in range(3)
        ]
    return result


def log_coefficients(series):
    value, linear, quadratic = series
    return linear / value, quadratic / value - (linear / value) ** 2 / 2


def check_exact_interpolation_mark():
    # A finite quadrature with a state-dependent likelihood that may vanish
    # at the endpoint and two exponentials with different exact derivatives.
    theta = F(1)
    coupling = F(2, 7)
    complete = [F(0), F(0), F(0)]
    direct = [F(0), F(0), F(0)]
    for state, weight in [(-1, F(1, 4)), (0, F(1, 4)), (2, F(1, 2))]:
        likelihood = F(0) if state == -1 else F(3, 2)
        h = F(1) + theta * (likelihood - 1)
        h_prime = likelihood - 1
        exp_values = [F(2 + state), F(3 - state)]
        local_rates = [F(1 + state), F(2 * state - 1)]
        factors = [[h, h_prime / coupling, F(0)]]
        for value, rate in zip(exp_values, local_rates):
            factors.append([
                value,
                value * rate / coupling,
                value * rate**2 / (2 * coupling**2),
            ])
        coefficients = product_to_degree_two(factors)
        for degree in range(3):
            complete[degree] += weight * coefficients[degree]

        common = weight * exp_values[0] * exp_values[1]
        total_rate = sum(local_rates)
        direct[0] += common * h
        direct[1] += common * (h_prime + h * total_rate)
        direct[2] += common * (
            2 * h_prime * total_rate + h * total_rate**2
        )
    assert complete == [
        direct[0], direct[1] / coupling, direct[2] / (2 * coupling**2)
    ]
    linear, quadratic = log_coefficients(complete)
    assert coupling * linear == direct[1] / direct[0]
    assert 2 * coupling**2 * quadratic == (
        direct[2] / direct[0] - (direct[1] / direct[0]) ** 2
    )


def check_wick_classical_trace_and_haar():
    for h, source, cubic, mark_hessian, haar in product(
        (F(3, 2), F(11, 8)),
        (F(0), F(2, 3), F(-11, 9)),
        (F(3, 4), F(-5, 7)),
        (F(1, 5), F(-4, 11)),
        (F(2, 9), F(0)),
    ):
        mean = -source / h
        covariance = 1 / h
        second = mean**2 + covariance
        third = mean**3 + 3 * mean * covariance
        direct = -cubic * third / 6 - mark_hessian * second / 2 + haar * mean

        action = cubic * mean**3 / 6 + mark_hessian * mean**2 / 2
        gaussian = -(cubic * mean + mark_hessian) / (2 * h)
        haar_shift = haar * mean
        assert direct == -action + gaussian + haar_shift


def check_stationary_orbit_frame_product():
    # Algebra F[x,y]/(x²,y²).  x and y model two even supported
    # source monomials of distinct Grassmann variables.
    def multiply(a, b):
        return [a[0] * b[0],
                a[0] * b[1] + a[1] * b[0],
                a[0] * b[2] + a[2] * b[0],
                a[0] * b[3] + a[1] * b[2] + a[2] * b[1] + a[3] * b[0]]

    orbit = [
        (F(1, 2), F(2, 3), F(1, 4)),
        (F(1, 2), F(-2, 3), F(-1, 4)),
    ]
    average = [F(0)] * 4
    insertion = [F(0)] * 4
    for weight, x_value, y_value in orbit:
        stationary = [F(1), x_value, y_value, x_value * y_value]
        remainder = [F(1, 5), F(3, 7), F(-1, 6), F(1, 8)]
        marked = multiply(stationary, remainder)
        average = [a + weight * b for a, b in zip(average, stationary)]
        insertion = [a + weight * b for a, b in zip(insertion, marked)]
    assert average[1:3] == [0, 0]
    assert average[3] == F(1, 6)  # average exp differs from exp of the average
    quotient = multiply([F(1), F(0), F(0), -average[3]], insertion)
    assert quotient == [F(1, 5), F(3, 7), F(-1, 6), F(1, 8)]


if __name__ == "__main__":
    check_exact_interpolation_mark()
    check_wick_classical_trace_and_haar()
    check_stationary_orbit_frame_product()
    print("PASS exact hard-zero second mark, Wick tree/trace, and stationary orbit checks")
