"""Bound the physical centered electric readout from real thermal Gram data."""

from fractions import Fraction


def projection_data(base, cut, powers, full, mixed, electric_square, *,
                    electric_powers=(), electric=None):
    """Return the Gram, two moment columns, and two squared norms at one spin.

    full(s), mixed(s) are the full square and real electric-full entry.
    electric_square is the electric square at base. Additional electric
    columns require electric(s) for their pairings. All queried cuts must
    be separated. Arithmetic can use rationals or outward-rounded balls.
    """
    electric_powers = tuple(electric_powers)
    columns = [(i, 0) for i in powers] + [(i, 1) for i in electric_powers]
    if electric_powers and electric is None:
        raise ValueError("Electric columns require their electric squares")
    entries = (full, mixed, electric)
    target_square_gap = 2 * cut - base
    gram = [[entries[a + b](base + i + j) for j, b in columns] for i, a in columns]
    mixed_column = [entries[a + 1](base + j) for j, a in columns]
    def divide(value, divisor):
        return Fraction(value, divisor) if isinstance(value, int) else value / divisor

    derivative_column = [divide(entries[a](cut + j - 1) - entries[a](cut + j + 1), 2)
                         for j, a in columns]
    derivative_square = divide(full(target_square_gap - 2) - 2 * full(target_square_gap)
                               + full(target_square_gap + 2), 4)
    return gram, mixed_column, derivative_column, electric_square, derivative_square


def residual_bound(data, electric_trial, derivative_trial):
    """Return the center and two squared residual norms. Their product bounds error squared."""
    gram, mixed, derivative, electric_norm, derivative_norm = data
    if not (len(gram) == len(electric_trial) == len(derivative_trial)):
        raise ValueError("The two trial vectors must have one entry for each Gram row")

    def dot(left, right):
        return sum(a * b for a, b in zip(left, right, strict=True))

    measured_electric = [dot(row, electric_trial) for row in gram]
    measured_derivative = [dot(row, derivative_trial) for row in gram]
    center = (dot(electric_trial, derivative) + dot(derivative_trial, mixed)
              - dot(electric_trial, measured_derivative))
    electric_residual = (electric_norm - 2 * dot(electric_trial, mixed)
                         + dot(electric_trial, measured_electric))
    derivative_residual = (derivative_norm - 2 * dot(derivative_trial, derivative)
                           + dot(derivative_trial, measured_derivative))
    return center, electric_residual, derivative_residual


def ward_contrast(mass, full, negative_derivative, mixed_derivatives):
    """(P - mass * delta)/Z^2 with one interval per original spin."""
    plus, minus = full
    slope_plus, slope_minus = negative_derivative
    mixed_plus, mixed_minus = mixed_derivatives
    return 2 * ((slope_plus - mass * plus) * mixed_minus
                - (slope_minus + mass * minus) * mixed_plus)
