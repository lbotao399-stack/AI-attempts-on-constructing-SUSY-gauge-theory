"""Exact finite replay of the terminal residual certificates."""

from itertools import product

from sympy import Matrix, Rational, diag, eye, zeros


def overlap_pair(slope):
    return Matrix([[1, slope], [-slope, 1]]) / (1 + slope**2)


def check_error(error, cap):
    margin = cap**2 * eye(2) - error.H * error
    assert margin == margin.H
    assert margin[0, 0] >= 0 and margin[1, 1] >= 0 and margin.det() >= 0


def main():
    gamma = diag(1, -1, 1, -1)
    terminal_gamma = diag(1, -1)
    checks = 0
    for first, second, weight, strength in product(
        (zeros(2), overlap_pair(1), overlap_pair(300)),
        (overlap_pair(0), overlap_pair(5)),
        (Rational(0), Rational(3, 5), Rational(1)),
        (Rational(1, 12), Rational(1, 4)),
    ):
        other_weight = {0: 1, Rational(3, 5): Rational(4, 5), 1: 0}[weight]
        rows = Matrix.hstack(other_weight * eye(2), weight * eye(2))
        fine = diag(first, second)
        source = rows.H
        pin = strength * source * rows
        fine_energy = fine.H * fine
        exact = fine + pin
        energy = fine_energy + pin
        assert gamma * exact * gamma == exact.H and gamma * source == source * terminal_gamma
        assert exact + exact.H == 2 * energy and rows * source == eye(2)
        checks += 1
        if exact.det() == 0:
            assert energy.det() == 0
            continue
        exact_inverse = exact.inv()
        assert exact_inverse.H * energy * exact_inverse == (exact_inverse + exact_inverse.H) / 2
        actual = (1 + strength) * (eye(2) - strength * rows * exact_inverse * source)
        if fine.det() == 0:
            assert actual.det() == 0
        for regularizer, height in product(
            (fine_energy, pin, energy, (fine_energy + 2 * pin) / 3),
            (Rational(1, 8), Rational(1, 2), Rational(1)),
        ):
            trial_inverse = (exact + height * regularizer).inv()
            right = trial_inverse * source
            left = gamma * right * terminal_gamma
            right_residual = source - exact * right
            left_residual = source - exact.H * left
            assert left == trial_inverse.H * source
            assert left_residual == gamma * right_residual * terminal_gamma
            corrected = (1 + strength) * (eye(2) - strength * (rows * right + left.H * right_residual))
            assert corrected - actual == (1 + strength) * strength * left_residual.H * exact_inverse * right_residual
            check_error(corrected - actual, (1 + strength) * (height / (1 + height))**2)
            if regularizer == fine_energy:
                check_error(corrected - actual, (1 + strength) * height**2 / (4 * (1 + height)))
            update = height * trial_inverse * regularizer
            series = zeros(4)
            for order in range(1, 6):
                series += update ** (order - 1) * trial_inverse
                assert exact_inverse - series == update**order * exact_inverse
                trial = (1 + strength) * (eye(2) - strength * rows * series * source)
                if order == 2:
                    assert trial == corrected
                check_error(trial - actual, (1 + strength) * (height / (1 + height))**order)
                checks += 1
            if fine.det() == 0 and weight == 0 and regularizer == energy:
                assert corrected == (1 + strength) * (height / (1 + height))**2 * eye(2)
                checks += 1
    for beta in range(2, 1500):
        order = 1
        while 2 ** (50 * (order - 1)) < beta**3:
            order += 1
        assert (Rational(2, 2**order))**50 * beta**3 <= 1
        checks += 1
    print(f"PASS {checks} exact terminal residual and order checks")


if __name__ == "__main__":
    main()
