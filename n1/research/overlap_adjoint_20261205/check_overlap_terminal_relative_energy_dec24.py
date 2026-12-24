"""Exact rational checks for the compensated relative energy comparison."""

from itertools import product

from sympy import Matrix, Rational, diag, eye, zeros


def overlap_pair(slope):
    return Matrix([[1, slope], [-slope, 1]]) / (1 + slope**2)


def positive(matrix):
    return matrix == matrix.H and matrix[0, 0] >= 0 and matrix[1, 1] >= 0 and matrix.det() >= 0


def main():
    mixed_form = Matrix([[2, 0, 1, 0], [0, 3, 0, 1], [1, 0, 3, 0], [0, 1, 0, 2]]) / 5
    checks = 0
    for first, second, row_weight, t, eta in product(
        (zeros(2), eye(2), overlap_pair(1), overlap_pair(400)),
        (zeros(2), overlap_pair(3)),
        (Rational(0), Rational(3, 5), Rational(1)),
        (Rational(1, 4), Rational(1, 100)),
        (Rational(0), Rational(1, 8), Rational(10), Rational(100)),
    ):
        other_weight = {0: 1, Rational(3, 5): Rational(4, 5), 1: 0}[row_weight]
        rows = Matrix.hstack(other_weight * eye(2), row_weight * eye(2))
        fine = diag(first, second)
        fine_inverse = diag(*(block.inv() if block.det() else zeros(2) for block in (first, second)))
        original = fine + t * rows.H * rows
        for inner in (eye(4), mixed_form, diag(1, Rational(1, 2), Rational(1, 3), 0)):
            energy = fine.H * inner * fine
            shifted_fine = fine + eta * energy
            compensator = (eye(4) + eta * energy * fine_inverse).det()
            assert compensator >= 1
            assert shifted_fine.det() == fine.det() * compensator
            shifted = shifted_fine + t * rows.H * rows
            factor = (1 + eta * t)**2
            old_weight_squared = abs(original.det())
            new_weight_squared = abs(shifted.det()) / compensator
            assert old_weight_squared / factor <= new_weight_squared <= old_weight_squared * factor
            checks += 1
            if original.det() == 0:
                assert shifted.det() == 0
                continue
            actual_inverse = original.inv()
            shifted_inverse = shifted.inv()
            scale = 1 + t
            actual_response = scale * (eye(2) - t * rows * actual_inverse * rows.H)
            trial_response = scale * (eye(2) - t * rows * shifted_inverse * rows.H)
            actual_form = actual_response.H * actual_response
            trial_form = trial_response.H * trial_response
            assert positive(trial_form - actual_form / factor)
            assert positive(factor * actual_form - trial_form)
            assert abs(trial_response.det()) * new_weight_squared == abs(fine.det()) * scale**2
            for zero_vector in fine.nullspace():
                assert trial_response * rows * zero_vector == zeros(2, 1)
            checks += 1
            update = eta * shifted_inverse * energy
            read = zeros(4)
            for order in range(1, 4):
                read += update ** (order - 1) * shifted_inverse
                assert actual_inverse - read == update**order * actual_inverse
                trial = scale * (eye(2) - t * rows * read * rows.H)
                difference = trial - actual_response
                cap = scale * t * eta**order / (1 + eta) ** (order - 1)
                assert positive(cap**2 * eye(2) - difference.H * difference)
                checks += 1
    print(f"PASS {checks} exact compensation, gap and repeated-read cases")


if __name__ == "__main__":
    main()
