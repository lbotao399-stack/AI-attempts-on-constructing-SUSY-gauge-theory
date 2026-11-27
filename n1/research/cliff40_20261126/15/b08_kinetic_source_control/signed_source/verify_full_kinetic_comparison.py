#!/usr/bin/env python3
"""Exact full exterior-algebra fixtures; analytic scope is in the proof."""
import argparse
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path

import sympy as sp


checks = []
fixtures = {}


def check(name, assertion, detail):
    if not bool(assertion):
        raise AssertionError(name)
    checks.append({"name": name, "passed": True, "detail": detail})


def zero_matrix(matrix):
    return all(sp.simplify(value) == 0 for value in matrix)


def absolute_square(value):
    return sp.simplify(sp.expand(value * sp.conjugate(value)))


def pfaffian_function(matrix):
    matrix = sp.ImmutableMatrix(matrix)

    @lru_cache(None)
    def evaluate(indices):
        if not indices:
            return sp.Integer(1)
        if len(indices) % 2:
            return sp.Integer(0)
        first = indices[0]
        return sp.expand(sum(
            (-1) ** (position + 1) * matrix[first, indices[position]]
            * evaluate(indices[1:position] + indices[position + 1:])
            for position in range(1, len(indices))
        ))

    return evaluate


def pfaffian(matrix):
    return pfaffian_function(matrix)(tuple(range(matrix.rows)))


def source_coefficients(D, C, complete_rows, selected_tags):
    # Complete invertible physical-coordinate substitution; external tag
    # restriction never removes any physical Berezin variable.
    transformed = complete_rows.inv().T * C * D * complete_rows.inv()
    evaluate = pfaffian_function(transformed)
    coefficients = {}
    prefactor = complete_rows.det() / pfaffian(C)
    for degree in range(len(selected_tags) + 1):
        for subset in combinations(selected_tags, degree):
            if degree % 2:
                coefficients[subset] = sp.Integer(0)
                continue
            complement = tuple(i for i in range(D.rows) if i not in subset)
            inversions = sum(i - position for position, i in enumerate(subset))
            coefficients[subset] = sp.expand(
                (-1) ** inversions * prefactor * evaluate(complement)
            )
    return coefficients


J = sp.Matrix([[0, 1], [-1, 0]])
sigma_1 = sp.Matrix([[0, 1], [1, 0]])
sigma_3 = sp.diag(1, -1)


def four_matrix(a, b, x, y=0, z=0):
    A = x * sigma_3 + y * sigma_1 + sp.I * z * sp.eye(2)
    return sp.BlockMatrix([
        [a * sp.eye(2), A],
        [-A.conjugate().T, b * sp.eye(2)],
    ]).as_explicit()


def evaluate_case(name, D0, complete_rows, selected_tags, mass, radius,
                  kinetic_eigenvalues, kinetic_basis=None):
    size = D0.rows
    C = sp.diag(*([J] * (size // 2)))
    gamma_5 = sp.diag(*([1] * (size // 2) + [-1] * (size // 2)))
    basis = sp.eye(size) if kinetic_basis is None else kinetic_basis
    F = complete_rows[list(selected_tags), :]
    output_C = C.extract(selected_tags, selected_tags)
    output_gamma = gamma_5.extract(selected_tags, selected_tags)
    D = D0 + mass * sp.eye(size)
    K = sp.simplify((D0 + D0.conjugate().T) / 2)
    H = K + mass * sp.eye(size)
    absolute_H = basis * sp.diag(*[
        abs(value + mass) for value in kinetic_eigenvalues
    ]) * basis.conjugate().T
    R = F.conjugate().T * F
    check(name + ": complete original structure",
          zero_matrix((C * D).T + C * D)
          and zero_matrix(D.conjugate().T - gamma_5 * D * gamma_5)
          and zero_matrix(F.conjugate() * C - output_C * F)
          and zero_matrix(F * gamma_5 - output_gamma * F),
          "Every physical coordinate and every chosen external tag is retained.")
    check(name + ": full kinetic absolute value",
          zero_matrix(basis * basis.conjugate().T - sp.eye(size))
          and zero_matrix(K - basis * sp.diag(*kinetic_eigenvalues)
                          * basis.conjugate().T)
          and all(value >= 0 for value in kinetic_eigenvalues)
          and zero_matrix(absolute_H ** 2 - H ** 2)
          and zero_matrix(absolute_H - absolute_H.conjugate().T),
          "The supplied complete eigenbasis is verified; every absolute eigenvalue is nonnegative.")
    new_matrix = D + absolute_H - H + radius * R
    old_matrix = D0 + abs(mass) * sp.eye(size) + radius * R
    check(name + ": new comparison structure",
          zero_matrix((C * new_matrix).T + C * new_matrix)
          and zero_matrix(new_matrix.conjugate().T
                          - gamma_5 * new_matrix * gamma_5)
          and zero_matrix((new_matrix + new_matrix.conjugate().T) / 2
                          - absolute_H - radius * R),
          "The same charge, chirality and whole positive Hermitian part remain.")
    coefficients = source_coefficients(D, C, complete_rows, selected_tags)
    norm_squared = sp.simplify(sum(
        radius ** len(subset) * absolute_square(value)
        for subset, value in coefficients.items()
    ))
    imaginary_probe = sp.simplify(pfaffian(
        C * (D + sp.I * radius * gamma_5 * R)
    ) / pfaffian(C))
    new_probe = sp.simplify(pfaffian(C * new_matrix) / pfaffian(C))
    old_probe = sp.simplify(pfaffian(C * old_matrix) / pfaffian(C))
    check(name + ": all exterior coefficients",
          len(coefficients) == 2 ** len(selected_tags)
          and all(value == 0 for subset, value in coefficients.items()
                  if len(subset) % 2),
          "All subsets are enumerated, including parity zeros and complete saturation.")
    check(name + ": exact imaginary chirality norm",
          sp.simplify(norm_squared - absolute_square(imaginary_probe)) == 0,
          "Independent complementary Pfaffian minors equal the full imaginary-probe norm.")
    check(name + ": refined and old comparison chain",
          new_probe >= 0 and old_probe >= new_probe
          and sp.simplify(new_probe ** 2 - norm_squared) >= 0,
          "Both comparisons and the complete norm inequality use exact rational arithmetic.")
    check(name + ": exact Hermitian improvement",
          all(value + abs(mass) - abs(value + mass) >= 0
              for value in kinetic_eigenvalues)
          and zero_matrix(old_matrix - new_matrix
                          - K - abs(mass) * sp.eye(size) + absolute_H),
          "The full source Gram and anti-Hermitian kinetic matrix cancel from the difference.")
    fixtures[name] = {
        "physical_coordinates": size,
        "external_tags": len(selected_tags),
        "all_subsets": len(coefficients),
        "nonzero_coefficients": sum(value != 0 for value in coefficients.values()),
        "mass": str(mass),
        "probe_radius": str(radius),
        "norm_squared": str(norm_squared),
        "new_probe": str(new_probe),
        "old_probe": str(old_probe),
        "strict_improvement": bool(old_probe > new_probe),
        "vacuum_coefficient": str(coefficients[()]),
        "saturation_coefficient": str(coefficients[tuple(selected_tags)]),
    }
    return coefficients, norm_squared, new_probe, old_probe


s = sp.Rational(1, 2592)
four_rows = sp.diag(2, 2, 3, 3)
ordered = source_coefficients(
    four_matrix(3, 5, 0), sp.diag(J, J), four_rows, tuple(range(4))
)
check("independent two-pair source ordering",
      ordered[()] == 15 and ordered[(0, 1)] == 20
      and ordered[(2, 3)] == 27 and ordered[(0, 1, 2, 3)] == 36,
      "Direct Berezin expansion independently fixes the complementary-minor signs.")

for label, mass in [("negative", -s), ("zero", sp.Integer(0)), ("positive", s)]:
    evaluate_case(
        "four-coordinate " + label,
        four_matrix(s, 2 * s, s, 2 * s, 3 * s),
        four_rows, tuple(range(4)), mass, 3 * s,
        [s, s, 2 * s, 2 * s],
    )

singular, norm_singular, new_singular, old_singular = evaluate_case(
    "negative mass exact kernel",
    four_matrix(0, 2 * s, s),
    four_rows, tuple(range(4)), -s, 3 * s,
    [0, 0, 2 * s, 2 * s],
)
check("negative kernel saturation retained",
      singular[()] == 0 and singular[(0, 1, 2, 3)] == 36
      and any(value != 0 for subset, value in singular.items() if len(subset) == 2),
      "The original vacuum vanishes but pair and full-saturation coefficients survive.")
check("strict gain at the singular negative mass",
      norm_singular == (324 ** 2 + 39 ** 2) * s ** 4
      and new_singular == 365 * s ** 2 and old_singular == 391 * s ** 2,
      "The new exact positive majorant is 365 s², versus 391 s², with s=1/2592.")

zero_coefficients, zero_norm, zero_new, zero_old = evaluate_case(
    "complete zero mass kernel", sp.zeros(4), four_rows, tuple(range(4)),
    sp.Integer(0), sp.Rational(1, 7), [0, 0, 0, 0],
)
check("complete kernel saturation equality",
      zero_coefficients[()] == 0
      and zero_norm == sp.Rational(1, 7) ** 4 * 36 ** 2
      and zero_new == zero_old == sp.Rational(36, 49),
      "The entire norm is carried by the retained top source coefficient.")

A = sp.BlockMatrix([
    [sigma_3 + sp.I * sp.eye(2), sp.Rational(1, 3) * sigma_1],
    [sp.Rational(2, 5) * sigma_3, sigma_1 + sp.I * sp.eye(2)],
]).as_explicit()
D0_eight = sp.BlockMatrix([
    [sp.diag(1, 1, 2, 2), A],
    [-A.conjugate().T, sp.diag(3, 3, 5, 5)],
]).as_explicit()
eight_rows = sp.diag(
    sp.kronecker_product(sp.Matrix([[1, 1], [0, 2]]), sp.eye(2)),
    sp.kronecker_product(sp.Matrix([[1, 0], [1, 1]]), sp.eye(2)),
)
evaluate_case(
    "eight-coordinate noncommuting full source Gram", D0_eight, eight_rows,
    tuple(range(8)), sp.Integer(-4), sp.Rational(2, 7),
    [1, 1, 2, 2, 3, 3, 5, 5],
)
check("noncommuting source and kinetic forms",
      not zero_matrix(
          (D0_eight + D0_eight.conjugate().T) / 2
          * (eight_rows.conjugate().T * eight_rows)
          - (eight_rows.conjugate().T * eight_rows)
          * (D0_eight + D0_eight.conjugate().T) / 2
      ),
      "The complete comparison does not assume simultaneous diagonalization with F†F.")
evaluate_case(
    "four tags on all eight physical coordinates", D0_eight, eight_rows,
    (0, 1, 4, 5), sp.Integer(-4), sp.Rational(2, 7),
    [1, 1, 2, 2, 3, 3, 5, 5],
)

rotation = sp.kronecker_product(
    sp.Matrix([[sp.Rational(3, 5), sp.Rational(4, 5)],
               [-sp.Rational(4, 5), sp.Rational(3, 5)]]), sp.eye(2)
)
full_rotation = sp.diag(rotation, rotation)
evaluate_case(
    "nondiagonal full kinetic absolute value",
    full_rotation * D0_eight * full_rotation.T,
    sp.diag(2, 2, 3, 3, 4, 4, 5, 5), tuple(range(8)),
    sp.Integer(-4), sp.Rational(2, 7),
    [1, 1, 2, 2, 3, 3, 5, 5], full_rotation,
)
check("nondiagonal kinetic fixture is not a scalar shift",
      not zero_matrix(full_rotation * sp.diag(1, 1, 2, 2, 3, 3, 5, 5)
                      * full_rotation.T - sp.diag(1, 1, 2, 2, 3, 3, 5, 5)),
      "The absolute-value matrix is tested after an invertible change of every physical coordinate.")

twelve_K_half = sp.diag(0, 0, 2 * s, 2 * s, 4 * s, 4 * s)
twelve_A = sp.diag(s * sigma_3, 2 * s * sigma_1, 3 * sp.I * s * sp.eye(2))
D0_twelve = sp.BlockMatrix([
    [twelve_K_half, twelve_A],
    [-twelve_A.conjugate().T, twelve_K_half],
]).as_explicit()
evaluate_case(
    "complete twelve-coordinate source algebra", D0_twelve,
    sp.diag(1, 1, 2, 2, 3, 3, 2, 2, 3, 3, 4, 4), tuple(range(12)),
    -s, s / 5, [0, 0, 2 * s, 2 * s, 4 * s, 4 * s] * 2,
)
check("complete twelve-coordinate enumeration size",
      fixtures["complete twelve-coordinate source algebra"]["all_subsets"] == 4096,
      "Every subset of a twelve-generator auxiliary algebra is included; no physical simulation is claimed.")

parser = argparse.ArgumentParser()
parser.add_argument("--output", type=Path)
arguments = parser.parse_args()
report = {
    "schema_version": 1,
    "scope": "Exact finite auxiliary full-algebra checks; not a proof of arbitrary-volume analysis.",
    "declared_grouped_checks": len(checks),
    "all_passed": all(item["passed"] for item in checks),
    "sympy_version": sp.__version__,
    "fixtures": fixtures,
    "checks": checks,
}
if arguments.output:
    arguments.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({
        "declared_grouped_checks": len(checks),
        "all_passed": report["all_passed"],
        "fixture_count": len(fixtures),
        "output": str(arguments.output),
    }))
else:
    print(json.dumps(report, indent=2))
