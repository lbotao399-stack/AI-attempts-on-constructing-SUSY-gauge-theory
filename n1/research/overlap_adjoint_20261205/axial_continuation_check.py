#!/usr/bin/env python3
"""Exact finite controls for axial_continuation.md; no floating calculations.

The eight-coordinate rational GW model and four-coordinate index-two model
are algebraic controls, not claims of new admitted lattice backgrounds.
The analytic note separately proves the actual flat-family/locality result.
"""

import argparse
import hashlib
import itertools
import json
from pathlib import Path

import sympy as sp


def pfaffian(matrix):
    if matrix.rows == 0:
        return sp.Integer(1)
    if matrix.rows == 2:
        return matrix[0, 1]
    total = 0
    for j in range(1, matrix.rows):
        remaining = [i for i in range(1, matrix.rows) if i != j]
        total += (-1) ** (j + 1) * matrix[0, j] * pfaffian(
            matrix.extract(remaining, remaining)
        )
    return sp.expand(total)


def insertion(matrix, rows):
    """Ordered original-field insertion, using every complementary minor."""
    dimension = matrix.rows
    degree = rows.rows
    total = 0
    for indices in itertools.combinations(range(dimension), degree):
        complement = [j for j in range(dimension) if j not in indices]
        epsilon = (-1) ** sum(j - i for i, j in enumerate(indices))
        total += epsilon * rows.extract(range(degree), indices).det() * pfaffian(
            matrix.extract(complement, complement)
        )
    return sp.expand(total)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    checks = []

    def check(name, value):
        if not value:
            raise AssertionError(name)
        checks.append(name)

    def zero(matrix):
        return all(sp.expand(x) == 0 for x in matrix)

    # Literal donor chir, spinJ, gamma_4; C is the frozen packet convention.
    chir = sp.diag(1, 1, -1, -1)
    spinj = sp.Matrix([[0, 1, 0, 0], [-1, 0, 0, 0],
                      [0, 0, 0, 1], [0, 0, -1, 0]])
    gamma4 = sp.Matrix([[0, 0, 1, 0], [0, 0, 0, 1],
                       [1, 0, 0, 0], [0, 1, 0, 0]])
    charge = -spinj * chir
    rotation = sp.Matrix([[0, 1], [-1, 0]])
    mass = sp.Symbol("m", real=True)

    d8 = sp.Rational(9, 25) * sp.eye(8) + sp.Rational(12, 25) * sp.kronecker_product(gamma4, rotation)
    chir8 = sp.kronecker_product(chir, sp.eye(2))
    charge8 = sp.kronecker_product(charge, sp.eye(2))
    sign8 = sp.Rational(5, 4) * chir8 * (sp.eye(8) - d8)
    d4 = sp.diag(0, 0, 1, 1)
    sign4 = chir * (sp.eye(4) - d4)

    models = [
        ("rational_eight", d8, chir8, charge8, sign8, sp.zeros(8), 0),
        ("index_two_control", d4, chir, charge, sign4, d4, 2),
    ]
    source_examples = []
    for name, operator, grading, c, sign, cutoff, expected_index in models:
        n = operator.rows
        identity = sp.eye(n)
        quarter = cutoff + sp.I * sign
        positive = c * (operator + mass * (identity - operator))
        negative = c * (operator - mass * (identity - operator))
        check(name + ":GW", zero(grading * operator + operator * grading - 2 * operator * grading * operator))
        check(name + ":Majorana_skew", zero(positive.T + positive))
        check(name + ":sign_Hermitian", sign.H == sign)
        check(name + ":sign_square", sign ** 2 == identity - cutoff)
        check(name + ":cutoff_annihilation", sign * cutoff == sp.zeros(n))
        check(name + ":kinetic_generator", zero(sign.T * c * operator + c * operator * sign))
        check(name + ":mass_generator", zero(sign.T * c * (identity - operator) - c * (identity - operator) * sign))
        check(name + ":quarter_unitary", quarter.H * quarter == identity)
        check(name + ":quarter_square", quarter ** 2 == 2 * cutoff - identity)
        check(name + ":quarter_fourth", quarter ** 4 == identity)
        check(name + ":mass_flip_all_m", zero(quarter.T * positive * quarter - negative))
        check(name + ":trace_index", sp.trace(sign) == sp.trace(grading * (identity - operator)) == expected_index)
        check(name + ":determinant_phase", quarter.det() == sp.I ** expected_index)

        # Every grade of one invertible complex row basis; no coordinate of
        # the original action is removed. The row convention is bilinear.
        basis = sp.eye(n)
        for i in range(n):
            for j in range(i + 1, n):
                basis[i, j] = sp.Rational(i + j + 1, 11) + sp.I * sp.Rational(j - i, 13)
        check(name + ":source_basis_invertible", basis.det() == 1)
        for degree in range(0, n + 1, 2):
            rows = basis[:degree, :]
            lhs = insertion(negative, rows * quarter)
            rhs = quarter.det() * insertion(positive, rows)
            check(name + f":source_degree_{degree}", sp.expand(lhs - rhs) == 0)
            source_examples.append({"model": name, "source_degree": degree, "rhs": str(rhs)})
        check(name + ":full_saturation", insertion(positive, basis) == 1)

    check("cutoff_square_is_not_fermion_parity", (d4 + sp.I * sign4) ** 2 != -sp.eye(4))
    check("index_two_jacobian_remains_minus_one", (d4 + sp.I * sign4).det() == -1)

    cosine = sp.Symbol("c", real=True)
    check("actual_free_radical_identity", sp.expand(5 - 4 * cosine - (2 - cosine) ** 2 - (1 - cosine ** 2)) == 0)
    check("locality_lower_bound_polynomial", sp.expand(4 * (2 - cosine) ** 2 - 3 * (5 - 4 * cosine) - (2 * cosine - 1) ** 2) == 0)
    limit_plus = chir * gamma4
    limit_minus = -chir * gamma4
    check("one_sided_limit_unitary", limit_plus.H * limit_plus == sp.eye(4))
    check("one_sided_limit_antiHermitian", limit_plus.H == -limit_plus)
    check("one_sided_difference_norm_squared_four", (limit_plus - limit_minus).H * (limit_plus - limit_minus) == 4 * sp.eye(4))
    check("plus_to_cutoff_norm_squared_two", (limit_plus - sp.eye(4)).H * (limit_plus - sp.eye(4)) == 2 * sp.eye(4))
    check("minus_to_cutoff_norm_squared_two", (limit_minus - sp.eye(4)).H * (limit_minus - sp.eye(4)) == 2 * sp.eye(4))

    report = {
        "status": "passed",
        "author": "GPT-6 Astra Pro /root/overlap_axial",
        "human_operator": "Li Botao (李博滔)",
        "date": "2026-12-05",
        "timezone": "Asia/Shanghai",
        "input_main": "0c2c072c82f4277005d65c7e01bd26b176d83e1e",
        "donor_commit": "986dd35e0c0c930b90b0cd5886fb066ff7126be0",
        "arithmetic": "Exact SymPy rational/complex-rational and polynomial arithmetic; no floating calculations",
        "sympy_version": sp.__version__,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "proof_sha256": hashlib.sha256(Path(__file__).with_name("axial_continuation.md").read_bytes()).hexdigest(),
        "check_count": len(checks),
        "checks": checks,
        "source_examples": source_examples,
        "scope": "Finite algebraic controls retain every coordinate in each declared model. Models are not claimed admitted gauge fields. The analytic proof separately supplies the actual admitted flat-family discontinuity and locality-moment lower bound.",
        "excluded_claims": ["All-admitted index in 4Z", "Local mass protection", "Complete physical Z4 with square fermion parity", "Interacting RG symmetry transport", "Score credit"],
    }
    Path(args.output).write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "exact_check_count": len(checks), "output": args.output}))


if __name__ == "__main__":
    main()
