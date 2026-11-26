#!/usr/bin/env python3
"""Independent exact complex-convention check for local_mass_sources.md.

This three-mode full Fock specimen tests conjugation and source signs.
It is not the physical six-mode site or a lattice gauge measure. The
author's separate 64-dimensional test retains the full twelve-generator
site. This reviewer check deliberately uses a non-real Hermitian B and
non-real skew pairing A, so a mistaken transpose or adjoint cannot pass
merely because all tested coefficients happen to be real.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

import sympy as sp


def run() -> dict:
    q = 3
    dim = 1 << q
    all_modes = dim - 1

    def indices(mask: int) -> tuple[int, ...]:
        return tuple(i for i in range(q) if mask & (1 << i))

    annihilation = []
    for i in range(q):
        matrix = sp.zeros(dim)
        for source in range(dim):
            if source & (1 << i):
                matrix[source ^ (1 << i), source] = (
                    -1
                ) ** ((source & ((1 << i) - 1)).bit_count())
        annihilation.append(matrix)

    factor = sp.Matrix([
        [sp.Rational(1, 3), sp.I / 5],
        [sp.Rational(2, 7), sp.Rational(1, 4)],
        [-sp.I / 6, sp.Rational(3, 8)],
    ])
    b = sp.eye(q) + factor * factor.H
    pairing = sp.Matrix([
        [0, sp.Rational(1, 5) + sp.I / 7, sp.I / 11],
        [-sp.Rational(1, 5) - sp.I / 7, 0, sp.Rational(2, 9)],
        [-sp.I / 11, -sp.Rational(2, 9), 0],
    ])
    assert b == b.H and b != b.T
    assert pairing == -pairing.T and pairing != sp.conjugate(pairing)
    assert b * pairing != pairing * b

    # With three modes every product of two quadratic annihilation
    # terms vanishes, so this is the exact exponential.
    left = sp.eye(dim) - sum(
        (pairing[i, j] * annihilation[i] * annihilation[j]
         for i in range(q) for j in range(i + 1, q)),
        sp.zeros(dim),
    )

    def complementary_exterior(matrix: sp.MatrixBase) -> sp.Matrix:
        result = sp.zeros(dim)
        for row in range(dim):
            for column in range(dim):
                if row.bit_count() != column.bit_count():
                    continue
                rows = indices(all_modes ^ column)
                columns = indices(all_modes ^ row)
                minor = matrix.extract(rows, columns).det() if rows else 1
                result[row, column] = (
                    (-1) ** (sum(indices(row)) + sum(indices(column))) * minor
                )
        return result

    middle = complementary_exterior(b)
    full = sp.simplify(left * middle * left.H)
    full_inverse = full.inv()
    one_particle_inverse = b.inv()

    # This identity determines the same Gram block as half-conjugation,
    # but uses only rational complex arithmetic, with no numerical roots.
    for i in range(q):
        conjugated = full_inverse * annihilation[i] * full
        for j in range(q):
            residual = (
                conjugated * annihilation[j].H
                + annihilation[j].H * conjugated
                - one_particle_inverse[i, j] * sp.eye(dim)
            )
            assert sp.simplify(residual) == sp.zeros(dim)

    variables = sp.symbols("d0:3")
    full_polynomial = left * complementary_exterior(
        b + sp.diag(*variables)
    ) * left.H
    for mask in range(dim):
        monomial = sp.prod(variables[i] for i in indices(mask))
        coefficient = full_polynomial.applyfunc(
            lambda entry: sp.Poly(entry, *variables).coeff_monomial(monomial)
        )
        product = sp.eye(dim)
        for i in indices(mask):
            product = product * annihilation[i]
        assert sp.simplify(coefficient - product * full * product.H) == sp.zeros(dim)

    # General noncommuting positive-factor words can have a complex trace.
    vectors = [sp.Matrix([1, 0]), sp.Matrix([1, 1]), sp.Matrix([1, sp.I])]
    positive = [vector * vector.H for vector in vectors]
    complex_trace = sp.trace(positive[0] * positive[1] * positive[2])
    assert complex_trace == 1 + sp.I

    root = Path(__file__).resolve().parents[1]
    return {
        "status": "passed",
        "reviewer": "ChatGPT GPT-6 Astra Pro, bottleneck_audit",
        "arithmetic": "exact rational complex SymPy",
        "coherent_modes_in_review_specimen": q,
        "full_fock_dimension_in_review_specimen": dim,
        "one_particle_matrix_is_nonreal_hermitian": True,
        "pairing_is_nonreal_skew_and_noncommuting": True,
        "inverse_conjugation_car_identities": q * q,
        "complete_source_coefficients": dim,
        "three_positive_factors_trace": str(complex_trace),
        "proof_sha256": hashlib.sha256(
            (root / "local_mass_sources.md").read_bytes()
        ).hexdigest(),
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "scope": (
            "Independent finite complex-convention check only; no physical "
            "lattice, full-site substitute, analytic uniformity or score assertion."
        ),
    }


if __name__ == "__main__":
    payload = json.dumps(run(), indent=2, sort_keys=True) + "\n"
    output = Path(__file__).resolve().with_name("mass_source_complex_certificate.json")
    output.write_text(payload)
    print(payload, end="")
