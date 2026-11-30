"""Check the exact endpoint contact bounds and the equal-time Wilson spin integral."""

from fractions import Fraction
from itertools import combinations, product
from math import cos, pi, sin, sqrt
from statistics import fmean

mass = Fraction(-1, 2592)
assert 1 + 14 * mass > 0
assert 18 * Fraction(1, 14) / 64 == Fraction(9, 448)
assert 18 * Fraction(1, 7) / 32 == Fraction(9, 112)


def exact_average(terms):
    return sum(terms, Fraction()) / len(terms)


# On the four equally spaced angles, v=1-cos ranges over 0,1,2,1.
v = [Fraction(value) for value in (0, 1, 2, 1)]
for first, second in combinations(range(3), 2):
    third = next(index for index in range(3) if index not in {first, second})
    for external in range(4):
        projected = []
        for sample in product(range(4), repeat=3):
            d, e = v[sample[first]], v[sample[second]]
            numerator = (1 - d / 2) * (1 - e / 2) * 2 * (d + e)
            # Include angles pi/2, pi, with exactly half the circle per shift.
            keep = (external - sample[third]) % 4 in (1, 2)
            projected.append(numerator * keep)
        assert exact_average(projected) == Fraction(1, 4)


def check_integral(spatial):
    defects = [1 - cos(component) for component in spatial]
    b = 1 + float(mass) + sum(defects)
    sine_square = sum(sin(component) ** 2 for component in spatial)
    difference = b * b - 1 - sine_square
    gap = sqrt(difference ** 2 + 4 * b * b * sine_square)
    scalar = (1 + difference / gap) / (2 * b)
    assert 0 <= scalar <= 1 / b
    if sum(defects) >= 1:
        assert scalar >= 1 / 14
    # Compute the inverse by sampling the original four-dimensional symbol,
    # independently of its temporal reduction. Avoid cancellation at small k.
    steps = 8192
    values = []
    for mode in range(steps):
        time = (2 * mode + 1) * pi / steps
        real = b - cos(time)
        denominator = real * real + sin(time) ** 2 + sine_square
        values.append(real / denominator)
    assert abs(fmean(values) - scalar) < 3e-13


for momentum in [(0.17, -0.21, 0.04), (0.4, 0.6, 0.8), (0, pi/2, 0),
                 (pi, 0, 0), (pi, pi, pi), (1.3, -2.1, 0.8)]:
    check_integral(momentum)

# The exact zero spatial mode has scalar 0 at negative mass.
b = 1 + mass
assert (1 + (b * b - 1) / abs(b * b - 1)) / (2 * b) == 0
print("Magnetic bounds 9/448 and 9/112, three plane densities with four shifts, "
      "six independent temporal sums, and the exact zero spatial mode passed.")

# Test (8) against the independent finite thermal Wilson symbol, including
# both projected spins, the negative bare zero spatial mode and both parities.
for period in (3, 4, 5, 6, 9, 12, 99):
    frequencies = [(2 * mode + 1) * pi / period for mode in range(period)]
    for spatial in [(0, 0, 0), (0.025, 0, 0), (0, 0, pi), (0.6, -1.3, 2.1)]:
        b = 1 + float(mass) + sum(1 - cos(component) for component in spatial)
        sine_square = sum(sin(component) ** 2 for component in spatial)
        for spin in (-1, 1):
            responses = []
            for time in frequencies:
                real = b - cos(time)
                denominator = real * real + sin(time) ** 2 + sine_square
                responses.append(complex(real, -spin * sin(time)) / denominator)
            contact = fmean(response.real for response in responses)
            assert contact >= 0
            for time, response in zip(frequencies, responses):
                assert abs(response) >= abs(sin(time / 2)) * contact / 2
                if cos(time) <= 0:
                    assert response.real >= contact / 4

print("The complete finite Wilson symbols satisfy both thermal frequency bounds "
      "for 7 periods, 4 spatial momenta, and both temporal spins.")

# Eq. (11) in a noncommuting finite transfer representation. Trace the two
# orderings directly; all entries and all trace identities are rational.
def multiply(*matrices):
    value = ((1, 0), (0, 1))
    for other in matrices:
        value = tuple(tuple(sum(value[i][k] * other[k][j] for k in range(2))
                            for j in range(2)) for i in range(2))
    return value


def transpose(matrix):
    return tuple(zip(*matrix))


def inverse(matrix):
    (a, b), (c, d) = matrix
    reciprocal = Fraction(1, a * d - b * c)
    return ((d * reciprocal, -b * reciprocal), (-c * reciprocal, a * reciprocal))


def trace(matrix):
    return matrix[0][0] + matrix[1][1]


half_kinetic = ((Fraction(2, 3), 0), (0, Fraction(1, 4)))
potential = ((3, 1), (1, 2))
y = multiply(half_kinetic, potential)
potential_transfer = multiply(transpose(y), y)
electric_transfer = multiply(y, transpose(y))
assert potential_transfer != electric_transfer
row = ((1, -3), (2, 4))
for order in [row, transpose(row)]:
    relative = multiply(inverse(half_kinetic), inverse(potential), order,
                        potential, half_kinetic)
    for period in (2, 3, 6):
        electric = trace(multiply(*([electric_transfer] * period),
                                  transpose(relative), relative))
        thermal = trace(multiply(*([potential_transfer] * (period + 1)),
                                 transpose(order), inverse(potential_transfer), order))
        assert electric == thermal

print("Both relative magnetic transfer moments match exactly in a "
      "noncommuting kinetic and potential fixture for three periods.")

rotation = ((1, 0), (0, -1))
for period in (2, 3, 6):
    potential_expectation = trace(multiply(*([potential_transfer] * period),
                                         inverse(potential), row, potential))
    electric_expectation = trace(multiply(*([electric_transfer] * period),
                                        half_kinetic, row, inverse(half_kinetic)))
    assert potential_expectation == electric_expectation
    incident = trace(multiply(rotation, y, row, transpose(y),
                              *([electric_transfer] * (period - 1))))
    conjugated = trace(multiply(*([electric_transfer] * period), rotation,
                                half_kinetic, potential, row,
                                inverse(potential), inverse(half_kinetic)))
    assert incident == conjugated

print("Electric-cut cyclicity and the incident coherent source identity passed "
      "by exact rational traces at the three periods.")
