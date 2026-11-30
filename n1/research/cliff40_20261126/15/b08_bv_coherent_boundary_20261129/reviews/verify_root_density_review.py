#!/usr/bin/env python3
"""Independent full exterior-algebra check of the density CAR theorem.

This checks all 64 states of a complete auxiliary six-mode Fock algebra,
with a non-diagonal positive spatial/color matrix and nonzero complex
pairing involving all modes. It is not a Wilson-volume integration.
It adds zero primary method groups.
"""
from __future__ import annotations

import json
from itertools import combinations
import sympy as sp
from sympy.polys.matrices import DomainMatrix


def clean(matrix):
    return matrix.applyfunc(sp.expand)


def multiply(*matrices):
    """Use the exact Gaussian-rational domain, without symbolic expression swell."""
    factors = [DomainMatrix.from_Matrix(matrix).convert_to(sp.QQ_I).to_dense()
               for matrix in matrices]
    result = factors[0]
    for factor in factors[1:]:
        result = result.matmul(factor)
    return result.to_Matrix()


def canonical_operators():
    result = []
    for mode in range(6):
        entries = {}
        for column in range(64):
            if (column >> mode) & 1:
                entries[column ^ (1 << mode), column] = (
                    -1 if (column & ((1 << mode) - 1)).bit_count() % 2 else 1)
        result.append(sp.MutableSparseMatrix(64, 64, entries))
    return result


def exterior(matrix):
    entries = {(0, 0): sp.Integer(1)}
    for degree in range(1, 7):
        subsets = list(combinations(range(6), degree))
        for rows in subsets:
            row = sum(1 << item for item in rows)
            for columns in subsets:
                value = matrix.extract(rows, columns).det()
                if value:
                    column = sum(1 << item for item in columns)
                    entries[row, column] = value
    return sp.MutableSparseMatrix(64, 64, entries)


def main():
    identity = sp.eye(64)
    zero = sp.zeros(64)
    fermions = canonical_operators()
    for i in range(6):
        for j in range(6):
            assert fermions[i] * fermions[j] + fermions[j] * fermions[i] == zero
            assert fermions[i] * fermions[j].H + fermions[j].H * fermions[i] == (
                identity if i == j else zero)
    spatial = sp.Matrix([[3, 1, 1], [1, 4, 1], [1, 1, 5]])
    assert [spatial[:i, :i].det() for i in (1, 2, 3)] == [3, 11, 50]
    full_spatial = sp.kronecker_product(spatial, sp.eye(2))
    inverse_spatial = full_spatial.inv()
    pairing = sp.zeros(6)
    for i, j, value in (
        (0, 3, (1 + sp.I) / 5),
        (1, 4, (2 - sp.I) / 7),
        (2, 5, (1 + 2 * sp.I) / 11),
    ):
        pairing[i, j] = value
        pairing[j, i] = -value
    assert pairing + pairing.T == sp.zeros(6)
    assert full_spatial * pairing != pairing * full_spatial
    generator = sum(
        (-pairing[i, j] * fermions[i] * fermions[j]
         for i in range(6) for j in range(i + 1, 6)), sp.zeros(64))
    square = multiply(generator, generator)
    cube = multiply(square, generator)
    assert multiply(generator, cube) == zero
    exponential = clean(identity + generator + square / 2 + cube / 6)
    inverse_exponential = clean(identity - generator + square / 2 - cube / 6)
    assert multiply(exponential, inverse_exponential) == identity
    density = clean(full_spatial.det() * multiply(
        exponential, exterior(inverse_spatial), exponential.H))
    inverse_density = clean(multiply(
        inverse_exponential.H, exterior(full_spatial), inverse_exponential
    ) / full_spatial.det())
    assert density == density.H
    assert multiply(density, inverse_density) == identity
    sigma = (
        sp.Matrix([[0, 1], [1, 0]]),
        sp.Matrix([[0, -sp.I], [sp.I, 0]]),
        sp.Matrix([[1, 0], [0, -1]]),
    )
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    coefficients = sp.Matrix([[1, 2, -1], [2, -1, 3], [-3, 2, 4]])
    source = [sp.zeros(64) for _ in range(4)]
    for a in range(2):
        annihilation = sum(
            (sp.I * sigma[i][a, b] * coefficients[i, color] *
             fermions[2 * color + b]
             for i in range(3) for color in range(3) for b in range(2)),
            sp.zeros(64))
        creation = sum(
            (sp.I * (sigma[i] * epsilon)[a, b] * coefficients[i, color] *
             fermions[2 * color + b].H
             for i in range(3) for color in range(3) for b in range(2)),
            sp.zeros(64))
        source[a] = multiply(annihilation, density)
        source[a + 2] = multiply(density, creation)
    exact_metric = 2 * sum(
        (coefficients[i, :] * spatial.inv() * coefficients[i, :].T)[0]
        for i in range(3))
    direct_gram = sum(
        (multiply(source[a].H, inverse_density, source[a]) for a in range(4)),
        sp.zeros(64))
    assert clean(direct_gram - exact_metric * density) == zero
    # A nonzero off-diagonal density contact, checked before any half roots.
    i, j = 0, 2
    assert inverse_spatial[i, j] != 0
    mapped_bar_psi = -multiply(fermions[i], density, fermions[j].H)
    product_minus_contact = (
        multiply(density, fermions[j].H, inverse_density, fermions[i], density)
        - inverse_spatial[i, j] * density)
    assert clean(mapped_bar_psi - product_minus_contact) == zero
    print(json.dumps({
        "passed": True,
        "reviewer": "/root",
        "additional_primary_groups": 0,
        "complete_auxiliary_fock_states": 64,
        "canonical_modes": 6,
        "complete_spinor_outputs": 4,
        "positive_spatial_leading_minors": [3, 11, 50],
        "full_density_scalar_determinant": str(full_spatial.det()),
        "nonzero_complex_pairing_pairs": 3,
        "pairing_and_spatial_matrix_noncommute": True,
        "exact_complete_coherent_metric": str(exact_metric),
        "nonzero_off_diagonal_contact": str(inverse_spatial[i, j]),
        "full_four_row_congruence_identity": True,
        "physical_haar_integrals_evaluated": 0,
        "sympy_version": sp.__version__,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
