#!/usr/bin/env python3
"""Exact full-six-mode test of the pairing-independent source map.

All 64 Fock states and all twelve coherent Grassmann generators remain.
The rational complex specimen is auxiliary, not a Wilson gauge ensemble.
No floating-point square root or eigensolver is used.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path

import sympy as sp


Q = 6
DIM = 1 << Q


def indices(mask: int) -> tuple[int, ...]:
    return tuple(i for i in range(Q) if mask & (1 << i))


def clean(matrix: sp.MatrixBase) -> sp.MutableSparseMatrix:
    return sp.MutableSparseMatrix(matrix.applyfunc(sp.expand))


def equal(left: sp.MatrixBase, right: sp.MatrixBase, label: str) -> None:
    residual = clean(left - right)
    if residual:
        assert residual == sp.zeros(*residual.shape), label


def annihilator(i: int) -> sp.MutableSparseMatrix:
    return sp.MutableSparseMatrix(DIM, DIM, {
        (s ^ (1 << i), s): (-1) ** ((s & ((1 << i) - 1)).bit_count())
        for s in range(DIM) if s & (1 << i)
    })


def exterior(matrix: sp.MatrixBase) -> sp.MutableSparseMatrix:
    entries = {}
    for row in range(DIM):
        rr = indices(row)
        for col in range(DIM):
            if row.bit_count() != col.bit_count():
                continue
            cc = indices(col)
            value = sp.expand(matrix.extract(rr, cc).det()) if rr else sp.Integer(1)
            if value:
                entries[row, col] = value
    return sp.MutableSparseMatrix(DIM, DIM, entries)


def products(operators: list[sp.MatrixBase]) -> list[sp.MutableSparseMatrix]:
    result = [sp.MutableSparseMatrix(sp.eye(DIM))]
    for mask in range(1, DIM):
        last = mask.bit_length() - 1
        result.append(clean(result[mask ^ (1 << last)] * operators[last]))
    return result


def trace_pair(left: sp.MatrixBase, right: sp.MatrixBase) -> sp.Expr:
    """Tr(left right^dagger), from sparse entries, without matrix products."""
    ldict, rdict = left.todok(), right.todok()
    return sp.expand(sum(v * sp.conjugate(rdict.get(k, 0)) for k, v in ldict.items()))


def run() -> dict:
    identity = sp.MutableSparseMatrix(sp.eye(DIM))
    zero = sp.MutableSparseMatrix(DIM, DIM, {})
    c = [annihilator(i) for i in range(Q)]
    for i, j in itertools.product(range(Q), repeat=2):
        equal(c[i] * c[j] + c[j] * c[i], zero, "full annihilation CAR")
        equal(c[i] * c[j].H + c[j].H * c[i], identity if i == j else zero,
              "full adjoint CAR")

    # This is exactly m=-3/4: the positive spatial lower bound is x=1/4.
    # The nonreal unitary prevents accidental transpose/adjoint agreement.
    x = sp.Rational(1, 4)
    rotation = sp.eye(Q)
    rotation[0:2, 0:2] = sp.Matrix([[3, 4 * sp.I], [4 * sp.I, 3]]) / 5
    equal(rotation * rotation.H, sp.eye(Q), "one-particle unitary")
    bhalf = clean(rotation * sp.diag(1, 2, 1, 3, 1, 2) * rotation.H / 2)
    b = clean(bhalf * bhalf)
    binvhalf = clean(bhalf.inv())
    binv = clean(b.inv())
    assert b == b.H and b != b.T
    assert bhalf.det() == sp.Rational(3, 16)
    # The complete eigenvalues, with multiplicity, are fixed by construction.
    assert tuple(sorted(b.eigenvals().items(), key=lambda v: v[0])) == (
        (sp.Rational(1, 4), 3), (sp.Integer(1), 2), (sp.Rational(9, 4), 1)
    )

    ghalf = clean(bhalf.det() * exterior(binvhalf))
    g = clean(ghalf * ghalf)
    equal(g, b.det() * exterior(binv), "complete exterior square root")

    # All four pairing terms commute as even annihilation polynomials.
    pairing = sp.zeros(Q)
    e = identity
    pairing_data = [(0, 1, sp.Rational(1, 5)),
                    (2, 4, sp.I / 7),
                    (3, 5, (2 + sp.I) / 11),
                    (1, 3, sp.Rational(1, 13))]
    for i, j, value in pairing_data:
        pairing[i, j] = value
        pairing[j, i] = -value
        e = clean(e * (identity - value * c[i] * c[j]))
    assert pairing != sp.conjugate(pairing)
    assert clean(b * pairing - pairing * b) != zero[:Q, :Q]
    w = clean(e * ghalf)
    full = clean(w * w.H)
    equal(full, e * g * e.H, "unmodified complete density")
    assert full == full.H and full.det() > 0

    # Rational form of equation (5): c_i W = W a_i, W=E G^(1/2).
    # W is invertible, and F=WW^dagger, so its polar factor is unitary.
    a = [clean(sum((binvhalf[i, j] * c[j] for j in range(Q)), zero))
         for i in range(Q)]
    for i in range(Q):
        equal(c[i] * e, e * c[i], "pairing commutes with annihilator")
        equal(c[i] * w, w * a[i], "exact polar source intertwining")
    for i, j in itertools.product(range(Q), repeat=2):
        equal(a[i] * a[j] + a[j] * a[i], zero, "transformed nilpotent CAR")
        equal(a[i] * a[j].H + a[j].H * a[i], binv[i, j] * identity,
              "pairing-independent full Gram matrix")

    cprod, aprod = products(c), products(a)
    source_left = []
    polar_left = []
    gram_determinants = []
    for mask in range(DIM):
        left = clean(cprod[mask] * w)
        right = clean(w * aprod[mask])
        equal(left, right, "complete subset source intertwiner")
        source_left.append(left)
        polar_left.append(right)
        ii = indices(mask)
        gram = sp.expand(binv.extract(ii, ii).det()) if ii else sp.Integer(1)
        assert gram > 0
        assert gram <= x ** (-len(ii))
        pair = clean(aprod[mask] * aprod[mask].H)
        equal(pair * pair, gram * pair, "exact Gram norm polynomial")
        assert sp.trace(pair) == 2 ** (Q - len(ii)) * gram
        gram_determinants.append(str(gram))

    # Independently evaluate every original coherent-source trace coefficient
    # with increasing annihilation AND creation indices. The adjoint of
    # c_J reverses its indices, so retain the explicit reversal sign.
    direct_maps = []
    for product in cprod:
        by_row = {row: (column, value) for (row, column), value in product.todok().items()}
        direct_maps.append(by_row)
    full_entries = full.todok()
    coefficients = []
    odd_coefficients = 0
    for left_mask, right_mask in itertools.product(range(DIM), repeat=2):
        direct = sp.Integer(0)
        for row, (fine_left, sign_left) in direct_maps[left_mask].items():
            if row not in direct_maps[right_mask]:
                continue
            fine_right, sign_right = direct_maps[right_mask][row]
            direct += sign_left * sign_right * full_entries.get((fine_left, fine_right), 0)
        right_degree = right_mask.bit_count()
        reversal = (-1) ** (right_degree * (right_degree - 1) // 2)
        direct = sp.expand(reversal * direct)
        polar = reversal * trace_pair(polar_left[left_mask], polar_left[right_mask])
        assert direct == polar
        degree = left_mask.bit_count() + right_mask.bit_count()
        if degree % 2:
            assert direct == 0
            odd_coefficients += 1
        coefficients.append(str(direct))

    vacuum = sp.MutableSparseMatrix(DIM, DIM, {(0, 0): 1})
    equal(cprod[-1] * full * cprod[-1].H, vacuum, "all twelve generators saturated")

    # The whole coincident bar(psi)_i psi_j polynomial differs from the
    # product of its separately mapped linear factors by -B^-1_(j,i).
    for i, j in itertools.product(range(Q), repeat=2):
        whole = -a[j] * a[i].H
        separate = a[i].H * a[j]
        equal(whole - separate, -binv[j, i] * identity, "nonzero original contact")
    assert binv[0, 1] != 0 and sp.im(binv[0, 1]) != 0

    # Noncommuting time words in the complete density, at exact source degrees.
    # No coincident coefficient is replaced by a product of individual maps.
    chosen_masks = [0, 1, 3, 21, 42, 63]
    insertions = {
        mask: clean(cprod[mask] * full * cprod[mask].H)
        for mask in chosen_masks
    }
    denominator = sp.expand(sp.trace(full * full * full))
    assert denominator > 0
    assert clean(insertions[1] * insertions[3] - insertions[3] * insertions[1]) != zero
    word_results = []
    for word in [(1, 3, 21), (63, 0, 0), (42, 3, 1), (21, 42, 63)]:
        numerator = sp.expand(sp.trace(insertions[word[0]] * insertions[word[1]] * insertions[word[2]]))
        total_degree = 2 * sum(mask.bit_count() for mask in word)
        # The pure coherent estimate is stronger than the full-row bound.
        pure_budget = x ** (-total_degree // 2)
        assert sp.expand(numerator * sp.conjugate(numerator)) <= pure_budget ** 2 * denominator ** 2
        word_results.append({"masks": list(word), "total_source_degree": total_degree,
                             "pure_coherent_budget": str(pure_budget), "verified": True})

    old_square = sp.Rational(18145, 81)
    new_square = sp.Rational(5184, 2591)
    assert old_square / new_square == sp.Rational(47013695, 419904)

    # Independent finite sum for the retained-coincidence estimate (12a).
    # All 4^4 assignments remain; no diagonal time tuple is discarded.
    time_weights = [[sp.Rational((j + 2) * (t + 1) + 1, 17 + j + t)
                     for t in range(4)] for j in range(4)]
    spacing = sp.Rational(1, 7)
    all_time_sum = sp.Integer(0)
    collision_sum = sp.Integer(0)
    assignments = 0
    for times in itertools.product(range(4), repeat=4):
        weight = spacing ** 4 * sp.prod(time_weights[j][times[j]] for j in range(4))
        all_time_sum += weight
        if len(set(times)) < 4:
            collision_sum += weight
        assignments += 1
    full_time_product = sp.prod(spacing * sum(row) for row in time_weights)
    assert all_time_sum == full_time_product
    pair_budget = sp.Integer(0)
    for i, j in itertools.combinations(range(4), 2):
        pair = spacing ** 2 * sum(time_weights[i][t] * time_weights[j][t] for t in range(4))
        assert pair <= spacing * max(time_weights[i]) * (spacing * sum(time_weights[j]))
        pair_budget += pair * sp.prod(spacing * sum(time_weights[k]) for k in range(4) if k not in (i, j))
    assert collision_sum <= pair_budget

    # Sum every one of the 16 exterior-source subsets in (13a).
    weights = [sp.Rational(1, 3), sp.Rational(2, 5),
               sp.Rational(3, 7), sp.Rational(4, 9)]
    norms = [spacing * sum(row) for row in time_weights]
    subset_collision = sp.Integer(0)
    closed_collision = sp.Integer(0)
    for i, j in itertools.combinations(range(4), 2):
        pair = spacing ** 2 * sum(time_weights[i][t] * time_weights[j][t] for t in range(4))
        for mask in range(16):
            selected = [k for k in range(4) if mask & (1 << k)]
            if i not in selected or j not in selected:
                continue
            subset_collision += ((sp.sqrt(2) ** len(selected) - 1)
                                 * x ** (-sp.Rational(len(selected), 2))
                                 * weights[i] * weights[j] * pair
                                 * sp.prod(weights[k] * norms[k] for k in selected if k not in (i, j)))
        closed_collision += weights[i] * weights[j] * pair / x * (
            2 * sp.prod(1 + sp.sqrt(2 / x) * weights[k] * norms[k]
                        for k in range(4) if k not in (i, j))
            - sp.prod(1 + weights[k] * norms[k] / sp.sqrt(x)
                      for k in range(4) if k not in (i, j)))
    assert sp.expand(subset_collision - closed_collision) == 0
    root = Path(__file__).resolve().parent
    return {
        "status": "passed",
        "arithmetic": "exact rational complex SymPy; no floating-point roots",
        "coherent_modes": Q,
        "original_grassmann_generators": 2 * Q,
        "full_fock_dimension": DIM,
        "bare_mass_in_auxiliary_specimen": "-3/4",
        "spatial_lower_bound": str(x),
        "one_particle_matrix_is_nonreal_hermitian": True,
        "pairing_is_nonreal_and_noncommuting": True,
        "nonzero_pairing_terms": len(pairing_data),
        "original_car_identities": 2 * Q * Q,
        "linear_polar_intertwiners": Q,
        "full_gram_car_identities": 2 * Q * Q,
        "all_annihilation_subset_intertwiners": DIM,
        "all_gram_norm_polynomial_identities": DIM,
        "complete_coherent_source_trace_coefficients": DIM * DIM,
        "identically_zero_odd_coefficients": odd_coefficients,
        "source_degrees_retained": list(range(2 * Q + 1)),
        "saturation_coefficient": "vacuum rank-one operator with trace one",
        "coincident_contact_matrix_identities": Q * Q,
        "noncommuting_time_word_checks": word_results,
        "old_to_new_uniform_constant_squared": str(old_square / new_square),
        "complete_time_assignments_in_contact_sum": assignments,
        "retained_coincidence_pair_bounds": 6,
        "full_collision_polynomial_subsets": 16,
        "gram_determinants_sha256": hashlib.sha256("\n".join(gram_determinants).encode()).hexdigest(),
        "complete_coefficients_sha256": hashlib.sha256("\n".join(coefficients).encode()).hexdigest(),
        "proof_sha256": hashlib.sha256((root / "pairing_independent_source_bound.md").read_bytes()).hexdigest(),
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "scope": "Full six-coherent-mode algebraic specimen only. The analytic physical uniformity is proved separately; no Wilson-ensemble computation, C14 completion or score change is certified.",
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    payload = json.dumps(run(), indent=2, sort_keys=True) + "\n"
    if args.write:
        Path(__file__).with_name("pairing_independent_sources_certificate.json").write_text(payload)
    print(payload, end="")


if __name__ == "__main__":
    main()
