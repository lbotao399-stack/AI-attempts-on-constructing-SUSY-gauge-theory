"""Exact Schur, index and orientation checks on algebraic half-overlap fixtures.

The eight-coordinate fixtures test singular and invertible matrices, several
retained ranks, a spin-mixing compatible projector and complex basis phases.
They are not claimed to come from gauge links. Analytic decay and mass bounds
are proved in local_retained_schur.md.
"""

import importlib.util
from itertools import combinations
from pathlib import Path

import sympy as sp


spec = importlib.util.spec_from_file_location(
    "full_output", Path(__file__).with_name("check_local_mass_full_output.py"))
full_output = importlib.util.module_from_spec(spec)
spec.loader.exec_module(full_output)
pfaffian = full_output.pfaffian


def fixtures():
    pair = sp.Matrix([[0, 1], [-1, 0]])
    spinj = sp.diag(pair, pair, pair, pair)
    chir = sp.diag(1, 1, 1, 1, -1, -1, -1, -1)
    charge = spinj.inv() * chir
    # Two quaternionic doublets in each chirality. The mixing rotates their
    # two spin components into each other without changing the antiunitary.
    off = sp.Matrix([[0, sp.I], [sp.I, 0]])
    aligned = (3 * sp.eye(2)).row_join(4 * off).col_join(
        (-4 * off.H).row_join(3 * sp.eye(2))) / 5
    basis = sp.diag(aligned, aligned)
    assert basis.H * basis == sp.eye(8)
    assert basis * spinj == spinj * basis.conjugate()
    for null_pair in (False, True):
        operator = sp.diag(sp.eye(2) * int(not null_pair),
                           sp.eye(4) * sp.Rational(9, 25), sp.eye(2))
        operator[2:4, 4:6] = sp.eye(2) * sp.Rational(12, 25)
        operator[4:6, 2:4] = -operator[2:4, 4:6]
        assert operator * spinj == spinj * operator.conjugate()
        assert operator.H == chir * operator * chir
        assert operator + operator.H == 2 * operator.H * operator
        yield null_pair, operator, basis, chir, charge, spinj


def coefficient(skew, rows):
    return pfaffian(skew.row_join(-rows.T).col_join(
        rows.row_join(sp.zeros(rows.rows))))


def run():
    cases = 0
    source_cases = 0
    for null_pair, operator, basis, chir, charge, spinj in fixtures():
        for kept in ((0, 1), (0, 1, 4, 5), (0, 1, 4, 5, 6, 7)):
            discarded = [i for i in range(8) if i not in kept]
            left, right = basis[:, kept], basis[:, discarded]
            proj = left * left.H
            assert proj * chir == chir * proj
            assert proj * spinj == spinj * proj.conjugate()
            assert proj.T * charge == charge * proj
            assert proj != proj.conjugate() and proj * charge != charge * proj
            # Arbitrary complex one-vector phases alter each raw Pf(C_block).
            left = left * sp.diag(sp.I, *([1] * (left.cols - 1)))
            right = right * sp.diag(sp.I, *([1] * (right.cols - 1)))
            charge_left, charge_right = left.T * charge * left, right.T * charge * right
            hard = right.H * operator * right
            assert ((hard + hard.H) / 2).is_positive_definite
            extension = left - right * hard.inv() * right.H * operator * left
            soft = left.H * operator * extension
            grading = left.H * chir * left
            assert operator * extension == left * soft
            assert soft + soft.H == 2 * soft.H * soft
            assert soft * grading + grading * soft == 2 * soft * grading * soft
            assert sp.trace(grading * (sp.eye(left.cols) - soft)) == (
                sp.trace(chir * (sp.eye(8) - operator))) == 2 * int(null_pair)
            assert len(soft.nullspace()) == 2 * int(null_pair)
            hard_weight = pfaffian(charge_right * hard) / pfaffian(charge_right)
            soft_weight = pfaffian(charge_left * soft) / pfaffian(charge_left)
            assert hard_weight > 0 and soft_weight >= 0
            assert pfaffian(charge * operator) / pfaffian(charge) == hard_weight * soft_weight
            for degree in range(0, left.cols + 1, 2):
                for labels in combinations(range(left.cols), degree):
                    rows = sp.eye(left.cols)[list(labels), :]
                    actual = coefficient(charge * operator, rows * left.H) / pfaffian(charge)
                    reduced = coefficient(charge_left * soft, rows) / pfaffian(charge_left)
                    assert actual == hard_weight * reduced
                    if null_pair and len(kept) == 2 and degree == 2:
                        assert actual != 0
                    source_cases += 1
            cases += 1
    variable = sp.Symbol("v")
    compensated = (1 + variable)**3 * (1 + 3 * variable) / (1 + 2 * variable)**3
    derivative = 6 * variable**2 / ((1 + variable) * (1 + 2 * variable) * (1 + 3 * variable))
    assert sp.cancel(sp.diff(compensated, variable) / compensated - derivative) == 0
    print(f"{cases} Schur/index/orientation cases, {source_cases} even source coefficients, "
          "one compensation derivative: exact")


if __name__ == "__main__":
    run()
