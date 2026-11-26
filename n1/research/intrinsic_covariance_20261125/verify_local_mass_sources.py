#!/usr/bin/env python3
"""Exact finite identities supporting local_mass_sources.md.

The tested matrix is a six-coherent-mode algebraic specimen, not a Wilson
gauge measure. All 64 Fock states and all 12 original Grassmann coordinates
are present. Analytic volume/cutoff uniformity belongs to the written proof.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from functools import lru_cache
from pathlib import Path

import sympy as sp


Q = 6
DIM = 1 << Q
ALL = (1 << Q) - 1


def indices(mask: int) -> tuple[int, ...]:
    return tuple(i for i in range(Q) if mask & (1 << i))


def annihilator(i: int) -> sp.MutableSparseMatrix:
    entries = {}
    for source in range(DIM):
        if source & (1 << i):
            sign = (-1) ** ((source & ((1 << i) - 1)).bit_count())
            entries[source ^ (1 << i), source] = sign
    return sp.MutableSparseMatrix(DIM, DIM, entries)


def exact_equal(left: sp.MatrixBase, right: sp.MatrixBase, label: str) -> None:
    if left != right:
        nonzero = (left - right).todok()
        raise AssertionError(f"{label}: {len(nonzero)} nonzero entries")


def run() -> dict:
    identity = sp.eye(DIM)
    zero = sp.zeros(DIM)
    c = [annihilator(i) for i in range(Q)]
    car_checks = 0
    for i in range(Q):
        for j in range(Q):
            exact_equal(c[i] * c[j] + c[j] * c[i], zero, "annihilator CAR")
            exact_equal(
                c[i] * c[j].T + c[j].T * c[i],
                identity if i == j else zero,
                "adjoint CAR",
            )
            car_checks += 2

    # A non-diagonal positive W = R R^T. Its rank two is deliberate:
    # the polynomial also tests zero one-particle eigenvalues at x=0.
    factor = sp.Matrix([[1, 0], [2, 1], [0, -2], [-1, 1], [1, 2], [3, -1]]) / 8
    w = factor * factor.T
    b = sp.eye(Q) + w
    assert w.rank() == 2
    assert b.det() > 0

    # Three nonzero pairings; the full exponential is finite and exact.
    pairing = sp.zeros(Q)
    density_left = sp.MutableSparseMatrix(sp.eye(DIM))
    for i, j, value in [(0, 1, sp.Rational(1, 5)),
                        (2, 4, sp.Rational(1, 7)),
                        (3, 5, sp.Rational(1, 11))]:
        pairing[i, j] = value
        pairing[j, i] = -value
        density_left = density_left * (identity - value * c[i] * c[j])

    def complementary_coefficients(base: sp.MatrixBase) -> dict[int, sp.MutableSparseMatrix]:
        @lru_cache(maxsize=None)
        def minor(rows: tuple[int, ...], cols: tuple[int, ...]) -> sp.Expr:
            if not rows:
                return sp.Integer(1)
            return base.extract(rows, cols).det(method="domain-ge")

        coefficients = {}
        for selected in range(DIM):
            selected_indices = indices(selected)
            entries = {}
            for occupied_row in range(DIM):
                if occupied_row & selected:
                    continue
                occupied_i = indices(occupied_row)
                exterior_cols = indices(ALL ^ occupied_row)
                for occupied_col in range(DIM):
                    if occupied_col & selected or occupied_col.bit_count() != len(occupied_i):
                        continue
                    occupied_j = indices(occupied_col)
                    exterior_rows = indices(ALL ^ occupied_col)
                    exponent = sum(occupied_i) + sum(occupied_j)
                    exponent += sum(exterior_rows.index(s) + exterior_cols.index(s)
                                    for s in selected_indices)
                    rows = tuple(i for i in exterior_rows if not (selected & (1 << i)))
                    cols = tuple(i for i in exterior_cols if not (selected & (1 << i)))
                    value = (-1) ** exponent * minor(rows, cols)
                    if value:
                        entries[occupied_row, occupied_col] = value
            coefficients[selected] = sp.MutableSparseMatrix(DIM, DIM, entries)
        return coefficients

    bare_coeff = complementary_coefficients(w)
    shifted_coeff = complementary_coefficients(b)

    # Cauchy--Binet: all multiaffine coefficients at x_i=0 are explicit
    # sums of positive rank-one outer products, including every Fock degree.
    gram_vectors = 0
    for selected in range(DIM):
        selected_indices = indices(selected)
        gram = sp.zeros(DIM)
        for chosen_factor in [(), (0,), (1,), (0, 1)]:
            exterior_degree = len(selected_indices) + len(chosen_factor)
            if exterior_degree > Q:
                continue
            columns = [factor[:, i] for i in chosen_factor]
            columns += [sp.eye(Q)[:, i] for i in selected_indices]
            matrix = sp.Matrix.hstack(*columns) if columns else sp.zeros(Q, 0)
            vector = sp.zeros(DIM, 1)
            for occupied in range(DIM):
                if occupied.bit_count() != Q - exterior_degree:
                    continue
                exterior = indices(ALL ^ occupied)
                determinant = matrix.extract(exterior, tuple(range(exterior_degree))).det(
                    method="domain-ge"
                ) if exterior_degree else sp.Integer(1)
                vector[occupied] = (-1) ** sum(indices(occupied)) * determinant
            gram += vector * vector.T
            gram_vectors += 1
        exact_equal(bare_coeff[selected], gram, "Cauchy--Binet positive coefficient")

    # The shifted polynomial at x_i=1 is reconstructed coefficientwise
    # from the same positive matrices at x_i=0.
    for selected in range(DIM):
        reconstructed = sp.zeros(DIM)
        for larger in range(DIM):
            if (larger & selected) == selected:
                reconstructed += bare_coeff[larger]
        exact_equal(shifted_coeff[selected], reconstructed, "shifted polynomial")

    # Direct complementary-minor equality with det(B) Gamma(B^-1),
    # without relying on an invertible W at the zero mass-source point.
    inverse = b.inv()
    direct_entries = {}
    for i in range(DIM):
        ii = indices(i)
        for j in range(DIM):
            if i.bit_count() != j.bit_count():
                continue
            jj = indices(j)
            value = b.det() * (inverse.extract(ii, jj).det(method="domain-ge") if ii else 1)
            if value:
                direct_entries[i, j] = value
    direct = sp.MutableSparseMatrix(DIM, DIM, direct_entries)
    exact_equal(shifted_coeff[0], direct, "complementary exterior identity")

    full = density_left * shifted_coeff[0] * density_left.T
    full_coeff = {}
    for selected in range(DIM):
        product = sp.MutableSparseMatrix(identity)
        for i in indices(selected):
            product = product * c[i]
        direct_source = product * full * product.T
        from_polynomial = density_left * shifted_coeff[selected] * density_left.T
        exact_equal(direct_source, from_polynomial, "full mass-source sign and contact")
        full_coeff[selected] = sp.MutableSparseMatrix(from_polynomial)

    # A scalar mass at this physical site identifies all six source tags.
    site_coeff = []
    binomial_weight_checks = 0
    for k in range(Q + 1):
        site = sp.zeros(DIM)
        positive_budget = sp.zeros(DIM)
        for selected in range(DIM):
            if selected.bit_count() == k:
                site += shifted_coeff[selected]
            weight = math.comb(Q, k) - (
                math.comb(selected.bit_count(), k) if selected.bit_count() >= k else 0
            )
            assert weight >= 0
            positive_budget += weight * bare_coeff[selected]
            binomial_weight_checks += 1
        exact_equal(math.comb(Q, k) * shifted_coeff[0] - site,
                    positive_budget, "binomial positive budget")
        site_coeff.append(sp.MutableSparseMatrix(density_left * site * density_left.T))
    saturated = sp.zeros(DIM)
    saturated[0, 0] = 1
    exact_equal(site_coeff[Q], saturated, "all twelve Grassmann coordinates saturated")

    # Differentiated coincident bilinear maps retain the nilpotent contact:
    # F[bar(psi)_i psi_i] = -c_i F c_i^dagger, including every mass coefficient.
    coincident_checks = 0
    for selected in range(DIM):
        for i in range(Q):
            left = -c[i] * full_coeff[selected] * c[i].T
            right = zero if selected & (1 << i) else -full_coeff[selected | (1 << i)]
            exact_equal(left, right, "mixed bilinear/mass source coefficient")
            coincident_checks += 1

    assert site_coeff[0] * site_coeff[1] != site_coeff[1] * site_coeff[0]
    denominator = sp.trace(full * full * full)
    assert denominator > 0
    time_words = [(0, 1, 6), (1, 2, 3), (6, 6, 0), (2, 1, 2), (4, 2, 0)]
    trace_results = []
    for word in time_words:
        numerator = sp.trace(site_coeff[word[0]] * site_coeff[word[1]] * site_coeff[word[2]])
        budget = math.prod(math.comb(Q, k) for k in word)
        assert abs(numerator) <= budget * denominator
        trace_results.append({"degrees": list(word), "binomial_budget": budget,
                              "bound_verified_exactly": True})

    # Positivity of three factors does not imply positivity of their trace.
    vectors = [sp.Matrix([1, 0]), sp.Matrix([1, 1]), sp.Matrix([-1, 2])]
    positive = [v * v.T for v in vectors]
    negative_trace = sp.trace(positive[0] * positive[1] * positive[2])
    assert negative_trace == -1

    root = Path(__file__).resolve().parent
    return {
        "status": "passed",
        "arithmetic": "exact rational SymPy",
        "coherent_modes": Q,
        "original_real_grassmann_generators": 2 * Q,
        "full_fock_dimension": DIM,
        "nonzero_pairing_blocks": 3,
        "one_particle_positive_factor_rank": 2,
        "car_matrix_identities": car_checks,
        "cauchy_binet_positive_coefficients": DIM,
        "cauchy_binet_rank_one_terms": gram_vectors,
        "shifted_polynomial_coefficients": DIM,
        "canonical_mass_source_coefficients": DIM,
        "canonical_mass_source_matrix_entries": DIM ** 3,
        "physical_site_scalar_degrees": list(range(Q + 1)),
        "nonnegative_binomial_weights": binomial_weight_checks,
        "saturated_coefficient": "vacuum rank-one projector, trace 1",
        "coincident_bilinear_mass_coefficient_identities": coincident_checks,
        "noncommuting_time_word_checks": trace_results,
        "three_positive_factors_trace": str(negative_trace),
        "three_positive_factors_full_fermion_tensor_trace": str(DIM * negative_trace),
        "proof_sha256": hashlib.sha256((root / "local_mass_sources.md").read_bytes()).hexdigest(),
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "scope": "Finite algebraic identities only. The specimen is not a Wilson gauge measure; analytic uniformity uses the written proof and pinned physical transfer inputs.",
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true", help="write the checked JSON certificate")
    args = parser.parse_args()
    result = run()
    payload = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.write:
        (Path(__file__).resolve().parent / "local_mass_sources_certificate.json").write_text(payload)
    print(payload, end="")


if __name__ == "__main__":
    main()
