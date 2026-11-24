"""Exact finite matrix replay of the two normalized Majorana eliminations."""

from fractions import Fraction as F

import sympy as sp


def verify(matrix, first, second):
    first_precision = matrix + first.T * first
    first_output = 3 * sp.eye(first.rows) - 3 * first * first_precision.inv() * first.T
    next_precision = first_output + second.T * second
    terminal_sequential = 3 * sp.eye(second.rows) - 3 * second * next_precision.inv() * second.T
    joint_mean = second * first
    contact = F(4, 9)
    direct_precision = matrix + joint_mean.T * joint_mean / 4
    terminal_direct = sp.eye(second.rows) / contact - joint_mean * direct_precision.inv() * joint_mean.T / (9 * contact**2)
    assert terminal_direct == terminal_sequential

    # Duplicate the real flavor matrix as diag(A,A^T) before applying the
    # standard skew charge matrix. Its oriented Pfaffian ratio is det(A).
    sequential_body = first_precision.det() * next_precision.det() / 3 ** (first.rows + second.rows)
    direct_body = contact**second.rows * direct_precision.det()
    assert sequential_body == direct_body

    joint_precision = first_precision.row_join(-sp.sqrt(3) * first.T).col_join(
        (-sp.sqrt(3) * first).row_join(3 * sp.eye(first.rows) + second.T * second)
    )
    assert joint_precision.inv()[matrix.rows:, matrix.rows:] == next_precision.inv()
    return direct_body, terminal_direct[0, 0]


if __name__ == "__main__":
    first = sp.Matrix([[1, 1, 1, 1], [1, -1, 1, -1]]) / 2
    second = sp.Matrix([[3, 4]]) / 5
    matrix = sp.Matrix([[6, 1, -2, 0], [0, 3, 1, -1], [1, -1, 4, 2], [0, 1, -2, 5]]) / 4
    assert first * first.T == sp.eye(2) and second * second.T == sp.eye(1)
    assert matrix * matrix.T != matrix.T * matrix
    for mass in (F(-1, 2592), F(0), F(1, 2592)):
        body, terminal = verify(matrix + mass * sp.eye(4), first, second)
        assert body > 0 and terminal > 0
    print("PASS: signed and zero masses, exact two-order Schur precisions, oriented Pfaffian factors, terminal contact, and lifted inverse block.")
