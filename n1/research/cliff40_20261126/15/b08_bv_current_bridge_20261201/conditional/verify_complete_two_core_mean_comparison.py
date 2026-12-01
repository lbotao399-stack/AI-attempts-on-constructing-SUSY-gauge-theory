#!/usr/bin/env python3
"""Exact full-source algebra for the two-core conditional comparison.

No interacting conditional or full Haar integral is evaluated.  The
finite inverse below is the actual free color-three entry of the full
Wilson matrix at the specified Abelian gauge field, with all four
spinor columns.  The other two color blocks remain in the analytic
conditional Pfaffian and are not replaced by this check.
"""

from functools import lru_cache
import argparse
import hashlib
import json
from pathlib import Path

import sympy as sp
from sympy.polys.matrices import DomainMatrix


PERIOD = 36
MASS = sp.Rational(1, 2592)
ID2 = sp.eye(2)
ID4 = sp.eye(4)
PAULI = (
    sp.Matrix([[0, 1], [1, 0]]),
    sp.Matrix([[0, -sp.I], [sp.I, 0]]),
    sp.diag(1, -1),
)
GENERATORS = tuple(-sp.I * matrix / 2 for matrix in PAULI)
GAMMA = (sp.diag(1, 1, -1, -1),) + tuple(
    sp.BlockMatrix([[sp.zeros(2), sp.I * sigma], [-sp.I * sigma, sp.zeros(2)]]).as_explicit()
    for sigma in PAULI
)
NONIDENTITY_LINK = (3 * ID2 - 4 * sp.I * PAULI[2]) / 5


def simplify(matrix):
    return matrix.applyfunc(sp.simplify)


def equal(first, second):
    assert first.shape == second.shape
    assert simplify(first - second) == sp.zeros(*first.shape)


def adjoint(link):
    return simplify(sp.Matrix(3, 3, lambda first, second:
        -2 * sp.trace(GENERATORS[first] * link * GENERATORS[second] * link.H)))


def covariance_group():
    rotations = (ID2,) + tuple(sp.I * sigma for sigma in PAULI)
    full_adjoint_sum = sp.zeros(3)
    for rotation in rotations:
        equal(rotation.H * rotation, ID2)
        assert sp.simplify(rotation.det()) == 1
        full_adjoint = adjoint(rotation)
        equal(full_adjoint.T * full_adjoint, sp.eye(3))
        full_adjoint_sum += full_adjoint
    equal(full_adjoint_sum, sp.zeros(3))
    equal(sp.kronecker_product(ID4, full_adjoint_sum), sp.zeros(12))
    for first in range(4):
        equal(GAMMA[first].H, GAMMA[first])
        for second in range(4):
            equal(GAMMA[first] * GAMMA[second] + GAMMA[second] * GAMMA[first],
                  (2 if first == second else 0) * ID4)
    return {"full_adjoint_rotations": 4, "retained_spinor_outputs": 4,
            "adjoint_sum": "zero full 3 by 3 matrix"}


def shift(site, direction, sign):
    result = list(site)
    result[direction] = (result[direction] + sign) % PERIOD
    return tuple(result)


@lru_cache(None)
def link(site, direction):
    if direction == 2 and site[0] in (PERIOD - 1, 0, 1) and site[1] % 3 == 0:
        return NONIDENTITY_LINK
    return ID2


def path_product(site, path):
    original_site = site
    value = ID2
    for direction, sign in path:
        if sign == 1:
            value = simplify(value * link(site, direction))
            site = shift(site, direction, 1)
        else:
            site = shift(site, direction, -1)
            value = simplify(value * link(site, direction).H)
    assert site == original_site
    return value


def full_clover(site, first, second):
    paths = (
        ((first, 1), (second, 1), (first, -1), (second, -1)),
        ((second, 1), (first, -1), (second, -1), (first, 1)),
        ((first, -1), (second, -1), (first, 1), (second, 1)),
        ((second, -1), (first, 1), (second, 1), (first, -1)),
    )
    leaves = [path_product(site, path) for path in paths]
    return simplify(sum((leaf - leaf.H for leaf in leaves), sp.zeros(2)) / 8)


def complete_clover_witness():
    equal(NONIDENTITY_LINK.H * NONIDENTITY_LINK, ID2)
    assert sp.simplify(NONIDENTITY_LINK.det()) == 1
    equal(adjoint(NONIDENTITY_LINK) * sp.Matrix([0, 0, 1]), sp.Matrix([0, 0, 1]))
    full_coefficients = []
    clovers_checked = 0
    for residue in range(3):
        site = (0, residue, 0, 0)
        expected = (sp.Integer(0), sp.Rational(-4, 5), sp.Rational(4, 5))[residue]
        for first in range(4):
            for second in range(first + 1, 4):
                curvature = full_clover(site, first, second)
                equal(curvature, expected * GENERATORS[2] if (first, second) == (1, 2)
                      else sp.zeros(2))
                clovers_checked += 1
        full_coefficients.append(expected)
    root_of_unity = (-1 + sp.I * sp.sqrt(3)) / 2
    positive_frequency = sp.simplify(sum(
        full_coefficients[residue] * root_of_unity**(-residue) for residue in range(3)))
    negative_frequency = sp.simplify(sum(
        full_coefficients[residue] * root_of_unity**residue for residue in range(3)))
    assert positive_frequency == 4 * sp.I * sp.sqrt(3) / 5
    assert negative_frequency == -positive_frequency
    equal((GAMMA[1] * GAMMA[2]).H * (GAMMA[1] * GAMMA[2]), ID4)
    return {"admitted_period": PERIOD, "full_clovers_checked": clovers_checked,
            "full_color_three_curvature": [str(value) for value in full_coefficients],
            "both_full_source_Fourier_coefficients": [str(positive_frequency), str(negative_frequency)]}


def full_symbol_and_admitted_face_response():
    mass = sp.Symbol("m", positive=True)
    laurent = sp.Symbol("z", nonzero=True)
    symbol = ((mass + sp.Rational(5, 2)) * ID4 + sp.I * sp.sqrt(3) * GAMMA[1] / 2
              - (ID4 - GAMMA[0]) * laurent / 2
              - (ID4 + GAMMA[0]) / (2 * laurent))
    expected = ((mass + sp.Rational(5, 2))**2 + sp.Rational(7, 4)
                - (mass + sp.Rational(5, 2)) * (laurent + 1 / laurent))**2
    assert sp.simplify(symbol.det() - expected) == 0
    polynomial = sp.Poly(sp.expand(laurent**2 * expected), laurent)
    assert polynomial.degree() == 4
    assert sp.simplify(polynomial.nth(4) - (mass + sp.Rational(5, 2))**2) == 0
    assert sp.simplify(polynomial.nth(0) - (mass + sp.Rational(5, 2))**2) == 0

    # Original N=36, l=3: deleting B=[9,15] leaves [16,35,0,8],
    # an open 29-sheet interval.  The source0 is at position20;
    # the A=[-3,3] endpoint sheets are positions17 and23.
    time_sheets = tuple(range(16, 36)) + tuple(range(9))
    assert len(time_sheets) == 29 and time_sheets.index(0) == 20
    number = 4 * len(time_sheets)
    wilson = sp.zeros(number)
    for time in range(len(time_sheets)):
        wilson[4 * time:4 * time + 4, 4 * time:4 * time + 4] = (
            (MASS + sp.Rational(5, 2)) * ID4 + sp.I * sp.sqrt(3) * GAMMA[1] / 2
        )
        if time + 1 < len(time_sheets):
            wilson[4 * time:4 * time + 4, 4 * time + 4:4 * time + 8] = -(ID4 - GAMMA[0]) / 2
            wilson[4 * time + 4:4 * time + 8, 4 * time:4 * time + 4] = -(ID4 + GAMMA[0]) / 2
    source = sp.zeros(4, number)
    # The original spatial N^{-3/2} smearing and the unitary full
    # spatial Fourier representation give one-period average1/3.
    source[:, 80:84] = 4 * sp.I * sp.sqrt(3) * GAMMA[1] * GAMMA[2] / 15
    domain = sp.QQ.algebraic_field(sp.sqrt(3))
    full_matrix = DomainMatrix.from_Matrix(wilson.T).convert_to(domain)
    full_source = DomainMatrix.from_Matrix(source.T).convert_to(domain)
    numerator, denominator = full_matrix.solve_den(full_source, method="rref")
    solution = numerator.to_Matrix().T / domain.to_sympy(denominator)
    equal(solution * wilson, source)
    left_face = -solution[:, 68:72] * (ID4 + GAMMA[0]) / 2
    right_face = -solution[:, 92:96] * (ID4 - GAMMA[0]) / 2
    both_faces = sp.Matrix.hstack(left_face, right_face)
    # Both time directions and every spinor source output remain.
    assert all(any(sp.simplify(both_faces[output, column]) != 0 for column in range(8))
               for output in range(4))
    squared_norm = sp.simplify(sp.trace(both_faces * both_faces.H))
    assert squared_norm.is_Rational and squared_norm > 0
    # Check the complete opposite momentum by its exact full-spinor
    # identity, including both original outward face matrices.
    spin_conjugation = sp.diag(*([GAMMA[0]] * len(time_sheets)))
    opposite_wilson = wilson.copy()
    for time in range(len(time_sheets)):
        opposite_wilson[4 * time:4 * time + 4, 4 * time:4 * time + 4] = (
            (MASS + sp.Rational(5, 2)) * ID4 - sp.I * sp.sqrt(3) * GAMMA[1] / 2
        )
    equal(opposite_wilson, spin_conjugation * wilson * spin_conjugation)
    opposite_solution = -GAMMA[0] * solution * spin_conjugation
    equal(opposite_solution * opposite_wilson, -source)
    opposite_faces = sp.Matrix.hstack(
        -opposite_solution[:, 68:72] * (ID4 + GAMMA[0]) / 2,
        -opposite_solution[:, 92:96] * (ID4 - GAMMA[0]) / 2,
    )
    assert sp.simplify(sp.trace(opposite_faces * opposite_faces.H) - squared_norm) == 0
    # Both actual nonzero source momenta are included in this value.
    full_squared_norm = 2 * squared_norm
    return {"full_laurent_symbol_dimension": 4, "nonunit_laurent_determinant": True,
            "admitted_period": PERIOD, "open_time_sheets": len(time_sheets),
            "retained_spinor_source_outputs": 4, "both_exterior_faces_retained": True,
            "full_period_three_source_face_norm_squared": str(full_squared_norm)}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-receipt", type=Path)
    args = parser.parse_args()
    result = {
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "input_commit": "890995fbbfb84c8b839ad648dcfa45799e28498f",
        "external_input_commit": "375d6163f41b28920b69e719b300b5aaa38eb3a5",
        "primary_exact_groups": 3,
        "groups": {"full_adjoint_covariance": covariance_group(),
                   "complete_original_clovers": complete_clover_witness(),
                   "full_symbol_and_complete_face_response": full_symbol_and_admitted_face_response()},
        "result": "PASS",
        "physical_Haar_integral_evaluated": False,
        "conditional_Haar_integral_evaluated": False,
        "original_signed_margin_proved": False,
        "new_completion_credit": 0,
    }
    output = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.write_receipt:
        args.write_receipt.write_text(output)
    print(output, end="")


if __name__ == "__main__":
    main()
