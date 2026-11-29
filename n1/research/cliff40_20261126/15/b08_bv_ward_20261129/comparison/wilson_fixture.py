#!/usr/bin/env python3
"""Exact complete Wilson contraction fixture, expressly not a gauge integral.

All 36 Majorana coordinates on 3 x 1 x 1 x 1 are integrated.  The
antiperiodic time seam, original four-leaf clovers, full spinor outputs,
and cap mass 1/2592 are retained.  The period-three cut has overlapping
supports: it is an auxiliary coefficient/block test, never the original
N^4 separated-cut calculation or a physical c2/determinant certificate.
"""
from __future__ import annotations

import sympy as sp
from sympy.polys.domains import QQ_I


def equal(left, right):
    if isinstance(left, sp.MatrixBase) or isinstance(right, sp.MatrixBase):
        assert left.shape == right.shape
        assert all(sp.cancel(value) == 0 for value in left - right)
    else:
        assert sp.cancel(left - right) == 0


def exact_product(*matrices):
    value = matrices[0].to_DM().convert_to(QQ_I)
    for matrix in matrices[1:]:
        value = value.matmul(matrix.to_DM().convert_to(QQ_I))
    return value.to_Matrix()


def pfaffian(matrix):
    """Complete exact skew Gaussian elimination, including pivot signs."""
    equal(matrix.T, -matrix)
    if matrix.rows == 0:
        return sp.S.One
    work = matrix.to_DM().convert_to(QQ_I).to_list()
    value = QQ_I.one
    for position in range(0, matrix.rows, 2):
        pivot = next((other for other in range(position + 1, matrix.rows)
                      if work[position][other] != QQ_I.zero), None)
        if pivot is None:
            return sp.S.Zero
        if pivot != position + 1:
            work[pivot], work[position + 1] = work[position + 1], work[pivot]
            for row in work:
                row[pivot], row[position + 1] = row[position + 1], row[pivot]
            value = -value
        entry = work[position][position + 1]
        value *= entry
        for first in range(position + 2, matrix.rows):
            for second in range(first + 1, matrix.rows):
                work[first][second] += (
                    work[position][second] * work[position + 1][first]
                    - work[position][first] * work[position + 1][second]) / entry
                work[second][first] = -work[first][second]
    return QQ_I.to_sympy(value)


def build_fixture():
    """Return full Wilson matrix and actual clover/source data.

    Ordering is time, spinor, color; source matrices have four rows.
    `rows` has eight columns: all chi(1) outputs, then all chi(0).
    No row is selected inside either four-spinor source.
    """
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    zero2 = sp.zeros(2)
    pauli = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    gamma = [sp.diag(1, 1, -1, -1)] + [
        zero2.row_join(sp.I * item).col_join((-sp.I * item).row_join(zero2))
        for item in pauli]
    charge = zero2.row_join(epsilon).col_join(epsilon.row_join(zero2))
    generators = [-sp.I * item / 2 for item in pauli]
    fundamental = [(sp.eye(2) - sp.I * item) / sp.sqrt(2) for item in pauli]
    rotation = [sp.Matrix([[1, 0, 0], [0, 0, -1], [0, 1, 0]]),
                sp.Matrix([[0, 0, 1], [0, 1, 0], [-1, 0, 0]]),
                sp.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 1]])]
    for first in range(4):
        equal(gamma[first].H, gamma[first])
        equal(charge * gamma[first] * charge.inv(), -gamma[first].T)
        for second in range(4):
            equal(gamma[first] * gamma[second] + gamma[second] * gamma[first],
                  2 * sp.eye(4) if first == second else sp.zeros(4))
    for direction in range(3):
        equal(fundamental[direction].H * fundamental[direction], sp.eye(2))
        equal(fundamental[direction].det(), 1)
        for color in range(3):
            transported = fundamental[direction] * generators[color] * fundamental[direction].H
            equal(transported, sum((rotation[direction][output, color] * generators[output]
                                    for output in range(3)), sp.zeros(2)))

    def link(time, direction):
        time %= 3
        if direction == 0:
            return fundamental[0] if time == 2 else sp.eye(2)
        return fundamental[(direction - 1 + time) % 3]

    def path(time, steps):
        result = sp.eye(2)
        for direction, sign in steps:
            if sign == 1:
                result *= link(time, direction)
                time += int(direction == 0)
            else:
                time -= int(direction == 0)
                result *= link(time, direction).H
        return sp.simplify(result)

    curvatures = {}
    for time in range(3):
        for first in range(4):
            for second in range(first + 1, 4):
                p, q = (first, 1), (second, 1)
                n, r = (first, -1), (second, -1)
                leaves = [(p, q, n, r), (q, n, r, p),
                          (n, r, p, q), (r, p, q, n)]
                curvature = sum((path(time, leaf) - path(time, leaf).H
                                 for leaf in leaves), sp.zeros(2)) / 8
                curvature = sp.simplify(curvature)
                equal(curvature.H, -curvature)
                equal(sp.trace(curvature), 0)
                coefficients = [sp.simplify(-2 * sp.trace(item * curvature))
                                for item in generators]
                equal(curvature, sum((coefficient * generator for coefficient, generator
                                      in zip(coefficients, generators)), sp.zeros(2)))
                curvatures[time, first, second] = coefficients

    mass = sp.Rational(1, 2592)
    wilson = (mass + 4) * sp.eye(36)
    for direction in range(4):
        forward = sp.zeros(36)
        for time in range(3):
            next_time = (time + 1) % 3 if direction == 0 else time
            adjoint = (rotation[0] if time == 2 else sp.eye(3)) if direction == 0 else (
                rotation[(direction - 1 + time) % 3])
            seam = -1 if direction == 0 and time == 2 else 1
            forward[12*time:12*(time+1), 12*next_time:12*(next_time+1)] = (
                seam * sp.kronecker_product(sp.eye(4), adjoint))
        equal(forward.H * forward, sp.eye(36))
        spin = sp.kronecker_product(sp.eye(3), gamma[direction], sp.eye(3))
        wilson -= ((sp.eye(36) - spin) * forward
                   + (sp.eye(36) + spin) * forward.H) / 2
    full_charge = sp.kronecker_product(sp.eye(3), charge, sp.eye(3))
    skew = full_charge * wilson
    equal(skew.T, -skew)

    chi, current_s, current_t = {}, {}, {}
    for time in range(3):
        chi[time], current_s[time], current_t[time] = (sp.zeros(4, 36) for _ in range(3))
        for color in range(3):
            clifford = sum((gamma[first] * gamma[second]
                            * curvatures[time, first, second][color]
                            for first in range(4) for second in range(first+1, 4)), sp.zeros(4))
            electric = sum((gamma[direction] * curvatures[time, 0, direction][color]
                            for direction in range(1, 4)), sp.zeros(4))
            for spinor in range(4):
                chi[time][:, 12*time + 3*spinor + color] = clifford[:, spinor]
                current_s[time][:, 12*time + 3*spinor + color] = (clifford * gamma[0])[:, spinor]
                current_t[time][:, 12*time + 3*spinor + color] = electric[:, spinor]
        equal(current_s[time], gamma[0] * chi[time] - 2 * current_t[time])
    rows = chi[1].T.row_join(chi[0].T)
    assert rows.rank() == 8
    return {"wilson": wilson, "skew": skew, "charge": charge,
            "full_charge": full_charge, "gamma": gamma, "mass": mass,
            "chi": chi, "current_s": current_s, "current_t": current_t,
            "rows": rows, "curvatures": curvatures}

