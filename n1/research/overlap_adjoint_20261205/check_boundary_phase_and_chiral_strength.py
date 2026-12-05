"""Exact Clifford, Wilson corner, and two-strength checks in the donor spin frame."""
from itertools import combinations, permutations, product
from pathlib import Path
import runpy

import sympy as sp


def clifford_and_degree(gamma, chirality):
    generators = [sp.I * chirality * matrix for matrix in gamma] + [chirality]
    orientation = sp.prod(generators).trace() / 4
    assert orientation in (-1, 1)
    for ordering in permutations(range(5)):
        inversions = sum(i > j for i, j in combinations(ordering, 2))
        trace = sp.prod(generators[k] for k in ordering).trace()
        assert trace / 32 == (-1)**inversions * orientation / 8
    for ordering in permutations(range(5), 4):
        assert sp.prod(generators[k] for k in ordering).trace() == 0
    corners = list(product((0, 1), repeat=4))
    wilson = [2 * sum(bits) - 1 for bits in corners]
    assert all(wilson)
    assert [bits for bits, mass in zip(corners, wilson) if mass < 0] == [(0,)*4]
    assert sp.factorial(4) * (8 * sp.pi**2 / 3) / (8 * 8 * sp.pi**2) == 1


def chiral_strengths(gamma, chirality):
    identity = sp.eye(8)
    plus = sp.kronecker_product((sp.eye(4) + chirality) / 2, sp.eye(2))
    minus = identity - plus
    skew = sp.kronecker_product(gamma[0], sp.Matrix([[0, 1], [-1, 0]]))
    regular = (identity + sp.Rational(3, 4) * skew).inv()
    paired = sp.diag(0, 1, 0, 1, 0, 1, 0, 1)
    mixed_rows = (3 * identity).row_join(4 * identity) / 5
    second_rows = sp.zeros(8).row_join(identity)

    def squared_density(matrix, rows, x, y):
        strength = x / (1 - x) * plus + y / (1 - y) * minus
        return (1-x)**4 * (1-y)**4 * (matrix + rows.H * strength * rows).det()

    checks = 0
    for first in (regular, minus, plus, paired, sp.zeros(8)):
        matrix = sp.diag(first, regular)
        index = (sp.kronecker_product(chirality, sp.eye(2)) * (identity-first)).trace()
        for rows in (mixed_rows, second_rows):
            assert rows * rows.H == identity
            for x, dilation in ((sp.Rational(1, 5), sp.Rational(3, 2)),
                                (sp.Rational(1, 7), sp.Rational(2, 3))):
                base = squared_density(matrix, rows, x, x)
                assert (base == 0) == (rows == second_rows and first.rank() < 8)
                tilted = squared_density(matrix, rows, x*dilation, x/dilation)
                assert tilted == dilation**index * base
                checks += 1
    return checks


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    packet = Path(__file__).resolve().parent
    gamma, chirality, _ = runpy.run_path(str(packet / "verify_overlap.py"))["spin_matrices"]()
    clifford_and_degree(gamma, chirality)
    print("240 Clifford traces, 16 Wilson corners, and the four-sphere prefactor passed.")
    print(f"{chiral_strengths(gamma, chirality)} exact squared source identities passed.")
