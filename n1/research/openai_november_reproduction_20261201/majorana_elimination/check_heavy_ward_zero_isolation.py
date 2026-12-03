"""Rational Bernstein coefficients for the homogeneous negative-mass Wilson block."""

from fractions import Fraction
from itertools import product


def determinant_part(x, y, z, cosine, mass_depth, *, remainder):
    spatial_cosine = 1 - mass_depth
    spatial_sine_squared = mass_depth * (2 - mass_depth)
    h = 1 - z * cosine
    first = x + spatial_cosine * y
    second = y + spatial_cosine * x
    third = mass_depth + spatial_cosine * (x + y) + 1 - z
    value = (first * second + h * (first + second)) * third
    value -= spatial_sine_squared * (
        (first + h) * x * (2 - x) + (second + h) * y * (2 - y)
    )
    if remainder:
        return value
    return value + third * (z - cosine) ** 2


def bernstein_line(samples):
    """Invert the Bernstein evaluation matrix at 0, 1/n, ..., 1."""
    first, last = samples[0], samples[-1]
    if len(samples) == 2:
        return [first, last]
    if len(samples) == 3:
        return [first, 2 * samples[1] - (first + last) / 2, last]
    assert len(samples) == 4
    left = 27 * samples[1] - 8 * first - last
    right = 27 * samples[2] - first - 8 * last
    return [first, (2 * left - right) / 18, (2 * right - left) / 18, last]


def coefficients(*, remainder):
    degrees = (3, 3, 2, 1, 3) if remainder else (3, 3, 3, 2, 3)
    z_interval = (-1, 0) if remainder else (0, 1)
    intervals = (
        (0, 2), (0, 2), z_interval,
        (Fraction(-7, 8), Fraction(-1, 2)), (0, Fraction(1, 2)),
    )
    grids = [
        [low + Fraction(j, degree) * (high - low) for j in range(degree + 1)]
        for (low, high), degree in zip(intervals, degrees)
    ]
    indices = [range(degree + 1) for degree in degrees]
    values = {
        index: determinant_part(
            *(grid[j] for grid, j in zip(grids, index)), remainder=remainder
        )
        for index in product(*indices)
    }
    for axis, degree in enumerate(degrees):
        for others in product(*(indices[:axis] + indices[axis + 1:])):
            line = [others[:axis] + (j,) + others[axis:] for j in range(degree + 1)]
            values.update(zip(line, bernstein_line([values[index] for index in line])))
    return values


def main():
    for remainder, size, zeros, floor in (
        (True, 384, 24, Fraction(3, 16)),
        (False, 768, 3, Fraction(23, 24)),
    ):
        values = coefficients(remainder=remainder)
        assert len(values) == size
        assert min(values.values()) == 0
        assert sum(value == 0 for value in values.values()) == zeros
        assert min(value for index, value in values.items() if index[0] + index[1]) == floor
        name = "remainder" if remainder else "determinant"
        print(f"{name}: {size} nonnegative coefficients, {zeros} zeros, "
              f"minimum with nonzero spatial index {floor}")


if __name__ == "__main__":
    main()
