#!/usr/bin/env python3
"""Exact checks for overlap_terminal_ridge_predictor_dec23.md."""

from fractions import Fraction


checks = 0


def identity(size):
    return [[Fraction(int(i == j)) for j in range(size)] for i in range(size)]


def transpose(matrix):
    return [list(row) for row in zip(*matrix)]


def add(left, right):
    return [[left[i][j] + right[i][j] for j in range(len(left))]
            for i in range(len(left))]


def subtract(left, right):
    return [[left[i][j] - right[i][j] for j in range(len(left))]
            for i in range(len(left))]


def scale(value, matrix):
    return [[value * entry for entry in row] for row in matrix]


def multiply(left, right):
    return [[sum(left[i][k] * right[k][j] for k in range(len(right)))
             for j in range(len(right[0]))] for i in range(len(left))]


def inverse(matrix):
    size = len(matrix)
    work = [matrix[i][:] + identity(size)[i] for i in range(size)]
    for column in range(size):
        pivot = next(row for row in range(column, size) if work[row][column])
        work[column], work[pivot] = work[pivot], work[column]
        factor = work[column][column]
        work[column] = [entry / factor for entry in work[column]]
        for row in range(size):
            if row != column:
                factor = work[row][column]
                work[row] = [work[row][j] - factor * work[column][j]
                             for j in range(2 * size)]
    return [row[size:] for row in work]


def trace(matrix):
    return sum(matrix[i][i] for i in range(len(matrix)))


def hs_squared(matrix):
    return sum(entry * entry for row in matrix for entry in row)


def ridge_phi(mean, lam):
    size = len(mean)
    real_mean = scale(Fraction(1, 2), add(mean, transpose(mean)))
    shifted_inverse = inverse(add(real_mean, scale(lam, identity(size))))
    first = multiply(multiply(transpose(mean), shifted_inverse), mean)
    second = multiply(multiply(transpose(mean), multiply(shifted_inverse, shifted_inverse)), mean)
    loss = subtract(subtract(identity(size), first), scale(lam, second))
    return trace(loss), multiply(transpose(mean), shifted_inverse), loss


# Exact 4x4 matrix fixtures. H_first and H_second do not commute.
H_first = [[Fraction(0), Fraction(-1, 2), Fraction(0), Fraction(0)],
           [Fraction(1, 2), Fraction(0), Fraction(0), Fraction(0)],
           [Fraction(0), Fraction(0), Fraction(0), Fraction(-1, 3)],
           [Fraction(0), Fraction(0), Fraction(1, 3), Fraction(0)]]
H_second = [[Fraction(0), Fraction(0), Fraction(-1, 4), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(0), Fraction(-2, 5)],
            [Fraction(1, 4), Fraction(0), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(2, 5), Fraction(0), Fraction(0)]]
A_first = inverse(add(identity(4), H_first))
A_second = inverse(add(identity(4), H_second))
assert multiply(A_first, transpose(A_first)) == scale(
    Fraction(1, 2), add(A_first, transpose(A_first)))
assert multiply(A_second, transpose(A_second)) == scale(
    Fraction(1, 2), add(A_second, transpose(A_second)))
checks += 2

for lam in [Fraction(1, 100), Fraction(1, 16), Fraction(1, 4)]:
    phi, ridge, formula_loss = ridge_phi(A_first, lam)
    direct_residual = subtract(identity(4), multiply(ridge, A_first))
    direct_loss = multiply(direct_residual, transpose(direct_residual))
    assert formula_loss == direct_loss
    # This block fixture makes B B* diagonal by 2x2 blocks.
    ridge_square = multiply(ridge, transpose(ridge))
    assert all(ridge_square[i][i] <= Fraction(1, 4) / lam for i in range(4))
    assert all(ridge_square[i][j] == 0 for i in range(4) for j in range(4) if i != j)
    checks += 3

    loop_phi, _, _ = ridge_phi(A_second, lam)
    epsilon_squared = hs_squared(subtract(A_first, A_second))
    constant = Fraction(8, 1) / lam + Fraction(12, 1) / (lam * lam)
    assert (phi - loop_phi) ** 2 <= constant * constant * epsilon_squared
    checks += 1

# Scalar circle-law fixtures: E|A|^2 = Re E A.
fixtures = [
    [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
    [Fraction(1), Fraction(1), Fraction(1), Fraction(1)],
    [Fraction(0), Fraction(1), Fraction(0), Fraction(1)],
    [Fraction(1, 5), Fraction(3, 5), Fraction(2, 5), Fraction(4, 5)],
]

for values in fixtures:
    mean = sum(values) / len(values)
    second = sum(value * value for value in values) / len(values)
    # Only fixtures on the scalar circle law are used in the exact loss test.
    if second != mean:
        continue
    for lam in [Fraction(1, 100), Fraction(1, 16), Fraction(1, 4)]:
        ridge = mean / (mean + lam)
        direct = sum((1 - ridge * value) ** 2 for value in values) / len(values)
        formula = 1 - mean * mean / (mean + lam) - lam * mean * mean / (mean + lam) ** 2
        assert direct == formula
        assert ridge * ridge <= Fraction(1, 4) / lam
        checks += 2

# General scalar algebra with abstract circle-compatible mean and second moment.
for mean_numerator in range(0, 101):
    mean = Fraction(mean_numerator, 100)
    for lam_denominator in [4, 8, 16, 32, 64, 100]:
        lam = Fraction(1, lam_denominator)
        ridge = mean / (mean + lam)
        loss = 1 - mean * mean / (mean + lam) - lam * mean * mean / (mean + lam) ** 2
        expanded = 1 - 2 * ridge * mean + ridge * ridge * mean
        assert loss == expanded
        assert loss >= 0
        checks += 2
        if loss < Fraction(1, 4):
            probability = 1 - 4 * loss
            normalization = lam ** -3 / probability
            assert normalization * probability * lam ** 3 == 1
            checks += 1

# Exact discarded-mean decomposition with the ridge chosen at coarse F.
actual = [Fraction(0), Fraction(1), Fraction(0), Fraction(1),
          Fraction(1), Fraction(1), Fraction(1), Fraction(1)]
fine_cells = [(0, 1), (2, 3), (4, 5), (6, 7)]
coarse_cells = [(0, 1, 2, 3), (4, 5, 6, 7)]
fine_mean = {}
coarse_mean = {}
for cell in fine_cells:
    value = sum(actual[index] for index in cell) / len(cell)
    for index in cell:
        fine_mean[index] = value
for cell in coarse_cells:
    value = sum(actual[index] for index in cell) / len(cell)
    for index in cell:
        coarse_mean[index] = value

for lam in [Fraction(1, 100), Fraction(1, 16), Fraction(1, 4)]:
    ridge = [coarse_mean[i] / (coarse_mean[i] + lam) for i in range(8)]
    full = sum((1 - ridge[i] * actual[i]) ** 2 for i in range(8)) / 8
    variance = sum((ridge[i] * (actual[i] - fine_mean[i])) ** 2 for i in range(8)) / 8
    discarded = sum((ridge[i] * (fine_mean[i] - coarse_mean[i])) ** 2 for i in range(8)) / 8
    coarse = sum((1 - ridge[i] * coarse_mean[i]) ** 2 for i in range(8)) / 8
    assert full == variance + discarded + coarse
    checks += 1

print(f"PASS {checks} exact checks")
