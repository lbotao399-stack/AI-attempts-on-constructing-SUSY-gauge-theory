"""Exact finite certificates for dyadic one-adjoint-Majorana normalization.

All calculations use rational or rational-complex arithmetic.  The
all-volume proof is in dyadic_majorana_normalization.md.  This script
checks noncommuting SU(2)-adjoint backgrounds, including an exactly
negative background Pfaffian inside the new normalization interval.
"""

import json

import sympy as sp
from sympy.physics.matrices import msigma
from sympy.polys.domains import QQ_I
from sympy.polys.matrices import DomainMatrix


SPATIAL = [
    sp.kronecker_product(msigma(2), msigma(j)) for j in (1, 2, 3)
]
TEMPORAL = sp.kronecker_product(msigma(1), sp.eye(2))
CHARGE = SPATIAL[1] * TEMPORAL

# A quaternion divided by its norm defines an SU(2) link.  Its adjoint
# rotation uses only the entries below and their integer squared norm.
QUATERNIONS = [
    [(20, 2, 0, -1), (20, -1, -3, 1), (20, -2, 0, -1)],
    [(20, 0, -1, 1), (20, 0, 1, 3), (20, 1, 1, 0)],
]


def adjoint_rotation(quaternion):
    w, x, y, z = map(sp.Integer, quaternion)
    squared = w * w + x * x + y * y + z * z
    return sp.Matrix([
        [squared - 2 * y * y - 2 * z * z,
         2 * (x * y - w * z), 2 * (x * z + w * y)],
        [2 * (x * y + w * z),
         squared - 2 * x * x - 2 * z * z, 2 * (y * z - w * x)],
        [2 * (x * z - w * y), 2 * (y * z + w * x),
         squared - 2 * x * x - 2 * y * y],
    ]) / squared


def exact_pfaffian(matrix):
    """Skew Gaussian elimination over the exact Gaussian rational field."""
    assert matrix.rows == matrix.cols and matrix.rows % 2 == 0
    assert matrix + matrix.T == sp.zeros(matrix.rows)
    entries = [
        [QQ_I.from_sympy(sp.expand(value)) for value in row]
        for row in matrix.tolist()
    ]
    result = QQ_I.one
    for first in range(0, len(entries) - 1, 2):
        pivot_column = next(
            (j for j in range(first + 1, len(entries))
             if entries[first][j]),
            None,
        )
        if pivot_column is None:
            return sp.Integer(0)
        if pivot_column != first + 1:
            entries[first + 1], entries[pivot_column] = (
                entries[pivot_column], entries[first + 1]
            )
            for row in entries:
                row[first + 1], row[pivot_column] = (
                    row[pivot_column], row[first + 1]
                )
            result = -result
        pivot = entries[first][first + 1]
        result *= pivot
        for i in range(first + 2, len(entries)):
            for j in range(i + 1, len(entries)):
                entries[i][j] += (
                    entries[first + 1][i] * entries[first][j]
                    - entries[first][i] * entries[first + 1][j]
                ) / pivot
                entries[j][i] = -entries[i][j]
    return QQ_I.to_sympy(result)


def exact_determinant(matrix):
    domain_matrix = DomainMatrix.from_Matrix(matrix).convert_to(QQ_I)
    return QQ_I.to_sympy(domain_matrix.det())


def one_slice_wilson(links, kappa):
    """One periodic spatial site; three self-links, no temporal hopping."""
    matrix = sp.eye(12)
    for gamma, rotation in zip(SPATIAL, links):
        matrix -= kappa * (
            sp.kronecker_product(sp.eye(4) - gamma, rotation)
            + sp.kronecker_product(sp.eye(4) + gamma, rotation.T)
        )
    return matrix


def slab_majorana(links_by_time, kappa):
    count = len(links_by_time)
    wilson = sp.zeros(12 * count)
    for time, links in enumerate(links_by_time):
        wilson[12 * time:12 * (time + 1),
               12 * time:12 * (time + 1)] = one_slice_wilson(links, kappa)
        if time + 1 < count:
            wilson[12 * time:12 * (time + 1),
                   12 * (time + 1):12 * (time + 2)] = (
                -kappa * sp.kronecker_product(
                    sp.eye(4) - TEMPORAL, sp.eye(3)
                )
            )
            wilson[12 * (time + 1):12 * (time + 2),
                   12 * time:12 * (time + 1)] = (
                -kappa * sp.kronecker_product(
                    sp.eye(4) + TEMPORAL, sp.eye(3)
                )
            )
    charge = sp.kronecker_product(
        sp.eye(count), sp.kronecker_product(CHARGE, sp.eye(3))
    )
    return charge * wilson


def run():
    assert CHARGE.T == -CHARGE
    assert CHARGE.conjugate().T * CHARGE == sp.eye(4)
    assert CHARGE.det() == 1
    assert exact_pfaffian(CHARGE) == -1
    for gamma in [TEMPORAL] + SPATIAL:
        assert gamma.conjugate().T == gamma
        assert CHARGE * gamma == -gamma.T * CHARGE

    # Calibrate the elimination's sign independently in dimension four.
    calibration = sp.Matrix([
        [0, 2, 3, 5], [-2, 0, 7, 11],
        [-3, -7, 0, 13], [-5, -11, -13, 0],
    ])
    assert exact_pfaffian(calibration) == 2 * 13 - 3 * 11 + 5 * 7

    links = [
        [adjoint_rotation(quaternion) for quaternion in row]
        for row in QUATERNIONS
    ]
    for row in links:
        for rotation in row:
            assert rotation.T * rotation == sp.eye(3)
            assert rotation.det() == 1
        assert row[0] * row[1] != row[1] * row[0]

    assert sp.Rational(1, 8) < sp.Rational(1, 7) < sp.Rational(1, 6)
    assert sp.Rational(1, 8) < sp.Rational(83, 500) < sp.Rational(1, 6)
    certificates = []
    for kappa in (sp.Rational(1, 7), sp.Rational(83, 500)):
        one_slice_values = []
        reflected_values = []
        for row in links:
            one_slice = one_slice_wilson(row, kappa)
            hermitian_part = sp.simplify(
                (one_slice + one_slice.conjugate().T) / 2
            )
            squares = sp.zeros(12)
            for rotation in row:
                difference = sp.eye(3) - rotation
                squares += kappa * sp.kronecker_product(
                    sp.eye(4), difference.T * difference
                )
            assert hermitian_part == (
                (1 - 6 * kappa) * sp.eye(12) + squares
            )

            half_majorana = slab_majorana([row], kappa)
            full_majorana = slab_majorana([row, row], kappa)
            half_pfaffian = exact_pfaffian(half_majorana)
            full_pfaffian = exact_pfaffian(full_majorana)
            assert half_pfaffian.is_Rational and half_pfaffian < 0
            assert abs(half_pfaffian) >= (1 - 6 * kappa) ** 6
            assert full_pfaffian.is_Rational
            assert full_pfaffian - half_pfaffian ** 2 > 0
            assert half_pfaffian ** 2 == exact_determinant(half_majorana)
            assert full_pfaffian ** 2 == exact_determinant(full_majorana)
            one_slice_values.append(str(half_pfaffian))
            reflected_values.append({
                "Pfaffian": str(full_pfaffian),
                "Pfaffian_minus_half_Pfaffian_squared": str(
                    full_pfaffian - half_pfaffian ** 2
                ),
                "strictly_positive_remainder": True,
            })

        mixed_majorana = slab_majorana(links, kappa)
        mixed_pfaffian = exact_pfaffian(mixed_majorana)
        assert mixed_pfaffian.is_Rational
        assert mixed_pfaffian ** 2 == exact_determinant(mixed_majorana)
        if kappa == sp.Rational(83, 500):
            expected = -sp.Rational(
                220971956323202198937139040911795322960363162791,
                743251481933334731580455638468265533447265625000000000000,
            )
            assert mixed_pfaffian == expected < 0
        certificates.append({
            "kappa": str(kappa),
            "one_slice_Pfaffians_in_canonical_orientation": one_slice_values,
            "reflected_two_slice_backgrounds": reflected_values,
            "mixed_two_slice_background_Pfaffian": str(mixed_pfaffian),
        })

    # Endpoint example: two nonidentity rotations with distinct fixed
    # axes.  The spatial Hermitian part is positive with exact diagonal
    # entries; no eigenvalue estimate or floating-point sign is used.
    endpoint_links = [
        adjoint_rotation((20, 1, 0, 0)),
        adjoint_rotation((20, 0, 1, 0)),
        sp.eye(3),
    ]
    endpoint_wilson = one_slice_wilson(endpoint_links, sp.Rational(1, 6))
    endpoint_hermitian = sp.simplify(
        (endpoint_wilson + endpoint_wilson.conjugate().T) / 2
    )
    endpoint_color_hermitian = sp.diag(
        sp.Rational(2, 1203), sp.Rational(2, 1203), sp.Rational(4, 1203)
    )
    assert endpoint_hermitian == sp.kronecker_product(
        sp.eye(4), endpoint_color_hermitian
    )
    endpoint_majorana = slab_majorana(
        [endpoint_links], sp.Rational(1, 6)
    )
    endpoint_pfaffian = exact_pfaffian(endpoint_majorana)
    assert endpoint_pfaffian.is_Rational and endpoint_pfaffian < 0
    assert abs(endpoint_pfaffian) >= sp.Rational(2, 1203) ** 6
    assert endpoint_pfaffian ** 2 == exact_determinant(endpoint_majorana)

    # The exponent relation used by the analytic induction:
    # new seam exponent = 1 + 2 * old seam exponent.
    exponent = 0
    for depth in range(1, 17):
        exponent = 1 + 2 * exponent
        assert exponent == 2 ** depth - 1

    print(json.dumps({
        "scope": (
            "Exact finite certificates; the all-volume theorem is "
            "proved in dyadic_majorana_normalization.md."
        ),
        "floating_point_used": False,
        "color_representation": "Three-dimensional adjoint of SU(2)",
        "one_Majorana_generators_per_spatial_site_and_time": 12,
        "one_site_charge_Pfaffian": str(
            exact_pfaffian(sp.kronecker_product(CHARGE, sp.eye(3)))
        ),
        "all_Pfaffian_squares_equal_exact_determinants": True,
        "negative_background_inside_kappa_less_than_one_sixth": True,
        "dyadic_seam_exponent_identity": True,
        "endpoint_kappa_one_sixth_example": {
            "quaternion_representatives": [
                [20, 1, 0, 0], [20, 0, 1, 0], [1, 0, 0, 0]
            ],
            "Hermitian_part_color_eigenvalues": [
                "2/1203", "2/1203", "4/1203"
            ],
            "one_slice_Pfaffian": str(endpoint_pfaffian),
            "strictly_nonzero": True,
        },
        "quaternion_representatives": QUATERNIONS,
        "certificates": certificates,
    }, indent=2))


if __name__ == "__main__":
    run()
