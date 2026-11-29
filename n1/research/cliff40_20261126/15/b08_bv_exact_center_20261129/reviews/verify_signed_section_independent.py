#!/usr/bin/env python3
"""Independent support-function replay of the signed section calculation."""
import json
from pathlib import Path
import sympy as sp

ROOT = Path(__file__).resolve().parent


def main():
    factor = sp.Matrix([[2, 1], [-1, 3]])
    gram = factor * factor.T
    center = sp.Matrix([2, -1])
    assert gram == sp.Matrix([[5, 1], [1, 10]])
    endpoints = []
    # Independent unit-circle parametrization of the entire ellipse.
    for point in [sp.Matrix([-1, 0]), sp.Matrix([-sp.Rational(3, 5), -sp.Rational(4, 5)])]:
        assert (point.T * point)[0] == 1
        output = center + factor * point
        assert output[0] == 0
        endpoints.append(output[1])
    assert sorted(endpoints) == [-sp.Rational(14, 5), 0]
    shifted = center[1] - gram[0, 1] * center[0] / gram[0, 0]
    radius = sp.sqrt(gram.det() * (gram[0, 0] - center[0] ** 2)) / gram[0, 0]
    assert [shifted - radius, shifted + radius] == sorted(endpoints)
    # At the endpoint of the numerator range the first PSD diagonal is zero.
    boundary_center = sp.Matrix([sp.sqrt(5), 4])
    boundary_point = -factor.row(0).T / sp.sqrt(5)
    assert (boundary_point.T * boundary_point)[0] == 1
    boundary_output = (boundary_center + factor * boundary_point).applyfunc(sp.simplify)
    assert boundary_output[0] == 0
    difference = gram - (boundary_output - boundary_center) * (boundary_output - boundary_center).T
    assert difference.applyfunc(sp.simplify) == sp.diag(0, sp.Rational(49, 5))
    # A one-dimensional error family checks the rank-one case without
    # inversion or a limiting positive-definite matrix.
    direction = sp.Matrix([2, -3])
    singular_gram = direction * direction.T
    singular_center = sp.Matrix([1, 2])
    parameter = -singular_center[0] / direction[0]
    assert abs(parameter) < 1
    singular_output = singular_center + parameter * direction
    assert singular_output == sp.Matrix([0, sp.Rational(7, 2)])
    assert singular_output[1] == singular_center[1] - singular_gram[0, 1] * singular_center[0] / singular_gram[0, 0]
    # Derive the ratio condition by the scalar support function of the
    # same factor, independently of the author's completed determinant.
    ratio = sp.Symbol("ratio", real=True)
    ratio_center = sp.Matrix([1, 4])
    linear = sp.Matrix([[1, -ratio]])
    support_squared = (linear * factor * factor.T * linear.T)[0]
    center_squared = (linear * ratio_center)[0] ** 2
    polynomial = sp.expand(center_squared - support_squared)
    assert polynomial == 6 * ratio ** 2 - 6 * ratio - 4
    roots = sp.solve(polynomial, ratio)
    assert roots == [sp.Rational(1, 2) - sp.sqrt(33) / 6,
                     sp.Rational(1, 2) + sp.sqrt(33) / 6]
    # Tangency vectors realize both roots, proving sharpness in this fixture.
    for root in roots:
        functional = (sp.Matrix([[1, -root]]) * factor).T
        required = -(sp.Matrix([[1, -root]]) * ratio_center)[0]
        point = sp.simplify(required / (functional.T * functional)[0]) * functional
        assert sp.simplify((point.T * point)[0]) == 1
        output = ratio_center + factor * point
        assert sp.simplify(output[0] - root * output[1]) == 0
        assert sp.simplify(output[1]) > 0
    receipt = {"status": "passed", "independent_method": "Unit-circle parametrization and exact scalar support function",
               "full_rank_section": [str(x) for x in sorted(endpoints)],
               "boundary_remaining_diagonal": "49/5",
               "rank_one_section": "7/2", "ratio_polynomial": str(polynomial),
               "ratio_endpoints": [str(x) for x in roots],
               "primary_scientific_groups_added": 0,
               "physical_centers_evaluated": 0}
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
