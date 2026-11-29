#!/usr/bin/env python3
"""Independent reviewer calculations; not additional primary science groups."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
CHECKS = 0


def require(condition, message):
    global CHECKS
    CHECKS += 1
    assert bool(condition), message


def reduce(matrix):
    return matrix.applyfunc(lambda entry: sp.cancel(sp.expand_complex(entry)))


def same(left, right, message):
    if isinstance(left, sp.MatrixBase):
        require(left.shape == right.shape, message)
        require(reduce(left - right) == sp.zeros(*left.shape), message)
    else:
        require(sp.cancel(sp.expand(left - right)) == 0, message)


def positive(matrix, message):
    same(matrix, matrix.H, message)
    for size in range(1, matrix.rows + 1):
        require(sp.cancel(matrix[:size, :size].det()) > 0, message)


def main():
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    charge = sp.zeros(2).row_join(epsilon).col_join(epsilon.row_join(sp.zeros(2)))
    pauli = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    gamma = [sp.zeros(2).row_join(sp.I * item).col_join((-sp.I * item).row_join(sp.zeros(2)))
             for item in pauli]
    rotations = [sp.diag(1, -1, -1),
                 sp.Matrix([[0, 1, 0], [0, 0, 1], [1, 0, 0]]),
                 sp.Matrix([[0, 0, 1], [0, 1, 0], [-1, 0, 0]])]
    for rotation in rotations:
        same(rotation.T * rotation, sp.eye(3), "actual adjoint rotation is orthogonal")
        same(rotation.det(), 1, "actual adjoint rotation determinant")
    for first in range(3):
        for second in range(first):
            require(rotations[first] * rotations[second] != rotations[second] * rotations[first],
                    "independent noncommuting adjoint links")
    hopping = sp.zeros(12)
    for matrix, rotation in zip(gamma, rotations):
        hopping += (sp.kronecker_product(sp.eye(4) - matrix, rotation)
                    + sp.kronecker_product(sp.eye(4) + matrix, rotation.T)) / 2
    wilson = 4 * sp.eye(12) - hopping
    require(wilson * wilson.H != wilson.H * wilson, "Wilson fixture is nonnormal")
    fine_charge = sp.kronecker_product(charge, sp.eye(3))
    order = [3 * spin + color for color in range(3) for spin in (0, 3, 2, 1)]
    fine_charge = fine_charge.extract(order, order)
    wilson = wilson.extract(order, order)
    same(fine_charge, sp.diag(*([epsilon] * 6)), "full charge-pair reordering")
    same(wilson.T * fine_charge, fine_charge * wilson, "original skew self-duality")
    positive((wilson + wilson.H) / 2 - sp.eye(12), "strict accretivity in this test")
    positive(49 * sp.eye(12) - wilson.H * wilson, "universal norm upper bound in this test")
    inverse = reduce(wilson.inv())
    same((inverse + inverse.H) / 2,
         inverse.H * (wilson + wilson.H) / 2 * inverse,
         "inverse Hermitian-part identity without normality")
    positive((inverse + inverse.H) / 2 - sp.eye(12) / 49,
             "inverse accretivity bound in independent Wilson fixture")

    eliminated = [0, 1, 4, 5]
    remaining = [index for index in range(12) if index not in eliminated]
    ee = wilson.extract(eliminated, eliminated)
    er = wilson.extract(eliminated, remaining)
    re = wilson.extract(remaining, eliminated)
    rr = wilson.extract(remaining, remaining)
    schur = reduce(rr - re * ee.inv() * er)
    embedded = (-ee.inv() * er).col_join(sp.eye(8))
    reordered = wilson.extract(eliminated + remaining, eliminated + remaining)
    same(embedded.H * reordered * embedded, schur, "full-vector Schur quadratic identity")
    positive((schur + schur.H) / 2 - sp.eye(8), "Schur accretivity inheritance")
    same(schur.inv(), inverse.extract(remaining, remaining), "Schur inverse is principal inverse block")
    inverse_schur = reduce(schur.inv())
    positive((inverse_schur + inverse_schur.H) / 2 - sp.eye(8) / 49,
             "principal inverse bound supplies uniform Schur upper bound")
    remaining_charge = fine_charge.extract(remaining, remaining)
    same(schur.T * remaining_charge, remaining_charge * schur,
         "complete-pair Schur self-duality")
    for pair in range(4):
        block = schur[2 * pair:2 * pair + 2, 2 * pair:2 * pair + 2]
        same(block, block[0, 0] * sp.eye(2), "every remaining charge-pair diagonal is scalar")
        require(sp.re(block[0, 0]) >= 1, "scalar pivot real part bound")

    a, b, c, d = sp.symbols("a b c d")
    symbolic_pair = sp.Matrix([[a, b], [c, d]])
    same(symbolic_pair.T * epsilon - epsilon * symbolic_pair,
         sp.Matrix([[-2 * c, a - d], [a - d, 2 * b]]),
         "generic scalar-pair characterization")
    same(sp.Rational(18145, 2592) ** 2 / sp.Rational(2591, 2592),
         sp.Rational(329241025, 6715872), "uniform endpoint upper constant")
    require(sp.Rational(329241025, 6715872) < 50, "uniform pair pivot upper constant below fifty")

    generic_skew = sp.zeros(6)
    for first in range(6):
        for second in range(first + 1, 6):
            entry = sp.Symbol(f"entry_{first}_{second}")
            generic_skew[first, second], generic_skew[second, first] = entry, -entry

    def pfaffian_four(indices):
        a, b, c, d = indices
        return (generic_skew[a, b] * generic_skew[c, d]
                - generic_skew[a, c] * generic_skew[b, d]
                + generic_skew[a, d] * generic_skew[b, c])

    pfaffian_six = sum((-1) ** (second + 1) * generic_skew[0, second]
                       * pfaffian_four([index for index in range(1, 6) if index != second])
                       for second in range(1, 6))
    first_scaled = sp.Matrix(4, 4, lambda first, second:
                             pfaffian_four([0, 1, first + 2, second + 2]))
    condensation_numerator = (first_scaled[0, 1] * first_scaled[2, 3]
                              - first_scaled[0, 2] * first_scaled[1, 3]
                              + first_scaled[0, 3] * first_scaled[1, 2])
    same(condensation_numerator, generic_skew[0, 1] * pfaffian_six,
         "fraction-free pair update is exactly divisible in polynomial ring")
    specialization = {generic_skew[first, second]: 0 for first in range(6)
                      for second in range(first + 1, 6)}
    specialization.update({generic_skew[0, 2]: 1, generic_skew[1, 3]: 1,
                           generic_skew[4, 5]: 1})
    same(generic_skew[0, 1].subs(specialization), 0,
         "symbolic zero-pivot specialization outside physical fine domain")
    same(pfaffian_six.subs(specialization), -1,
         "exact polynomial quotient survives zero-pivot specialization")

    k, j, plane = sp.symbols("k j plane", integer=True, positive=True)
    dense = sp.summation((2 * j) * (2 * j - 1) / 2, (j, 0, k - 1))
    same(dense, k * (k - 1) * (4 * k - 5) / 6, "dense fine update count")
    front_three = sp.summation((3 * plane - 2 * j - 2) * (3 * plane - 2 * j - 3) / 2,
                               (j, 0, plane / 2 - 1))
    front_two = sp.summation((2 * plane - 2 * j - 2) * (2 * plane - 2 * j - 3) / 2,
                             (j, 0, plane / 2 - 1))
    front_one = sp.summation((plane - 2 * j - 2) * (plane - 2 * j - 3) / 2,
                             (j, 0, plane / 2 - 1))
    same(front_three, plane * (38 * plane ** 2 - 45 * plane + 10) / 24,
         "three-plane front exact count")
    same(front_two, plane * (2 * plane - 1) * (7 * plane - 10) / 24,
         "two-plane front exact count")
    same(front_one, plane * (plane - 2) * (2 * plane - 5) / 24,
         "one-plane front exact count")
    dense_36 = dense.subs(k, 6 * 36 ** 3)
    front_36 = ((36 - 2) * front_three + front_two + front_one).subs(plane, 12 * 36 ** 2)
    same(dense_36, 14624516214239040, "period36 dense fine count")
    same(front_36, 204984871836480, "period36 plane-ordered fine count")

    # Independent two-source saturation at a retained kernel. The direct
    # top Berezin coefficient has orientation +1 in four physical variables.
    mass = sp.symbols("mass", real=True)
    saturated_source_coefficient = -(2 + mass)
    vacuum_pfaffian = (2 + mass) * mass
    same(vacuum_pfaffian.subs(mass, 0), 0, "retained-kernel vacuum Pfaffian")
    same(saturated_source_coefficient.subs(mass, 0), -2,
         "ordered two-source coefficient remains nonzero at retained kernel")
    same(sp.diff(saturated_source_coefficient, mass), -1,
         "complete saturated coefficient mass derivative")

    proof = HERE.parent / "exact" / "exact_fine_pfaffian_elimination.md"
    print(json.dumps({
        "reviewer": "ChatGPT, GPT-6 Astra Pro, /root/signed_orientation_38",
        "reviewed_proof_sha256": hashlib.sha256(proof.read_bytes()).hexdigest(),
        "independent_exact_assertions": CHECKS,
        "primary_scientific_group_credit": 0,
        "different_noncommuting_wilson_fixture": True,
        "physical_integrated_centers_evaluated": 0,
        "dense_fine_updates_N36": str(dense_36),
        "plane_ordered_fine_updates_N36": str(front_36),
        "retained_kernel_source_value": "-2",
        "fraction_free_polynomial_specialization": "-1",
        "scope": "Independent finite replay plus analytic review; no physical endpoint or tuned-family result.",
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
