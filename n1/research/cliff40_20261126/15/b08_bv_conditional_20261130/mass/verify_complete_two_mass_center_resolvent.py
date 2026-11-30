#!/usr/bin/env python3
"""Joined exact check of the complete polynomial two-mass source comparison.

This eight-generator algebra fixture is not a lattice approximation and does
not certify any physical signed endpoint, determinant margin, or trajectory.
Default execution compares the deterministic receipt without modifying files.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from functools import lru_cache
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
REPO = next(p for p in HERE.parents if (p / "n1").is_dir())
INPUT_COMMIT = "68306a29bb3d471f80a9a26ea6eef71748582087"
INPUT_TREE = "861cfa68c2399b576c5045c969661a8b6559d950"
PROOF = HERE / "complete_two_mass_center_resolvent.md"
RECEIPT = HERE / "complete_two_mass_center_resolvent_receipt.json"


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def git_blob(data: bytes) -> str:
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def clean(poly: dict[int, sp.Expr]) -> dict[int, sp.Expr]:
    return {key: value for key, expr in poly.items()
            if (value := sp.expand(expr)) != 0}


def product(left: dict[int, sp.Expr],
            right: dict[int, sp.Expr]) -> dict[int, sp.Expr]:
    result: dict[int, sp.Expr] = {}
    for first, first_value in left.items():
        for second, second_value in right.items():
            if first & second:
                continue
            swaps = sum((second & ((1 << k) - 1)).bit_count()
                        for k in range(8) if first & (1 << k))
            value = (-1 if swaps % 2 else 1) * first_value * second_value
            result[first | second] = result.get(first | second, 0) + value
    return clean(result)


def add(left: dict[int, sp.Expr],
        right: dict[int, sp.Expr]) -> dict[int, sp.Expr]:
    result = dict(left)
    for mask, value in right.items():
        result[mask] = result.get(mask, 0) + value
    return clean(result)


def scale(poly: dict[int, sp.Expr], scalar: sp.Expr) -> dict[int, sp.Expr]:
    return clean({mask: scalar * value for mask, value in poly.items()})


def exponential(poly: dict[int, sp.Expr]) -> dict[int, sp.Expr]:
    result = {0: sp.Integer(1)}
    power = result
    for degree in range(1, 5):
        power = product(power, poly)
        result = add(result, scale(power, sp.Rational(1, math.factorial(degree))))
    assert product(power, poly) == {}
    return result


def pfaffian(matrix: sp.Matrix) -> sp.Expr:
    @lru_cache(None)
    def recurse(indices: tuple[int, ...]) -> sp.Expr:
        if not indices:
            return sp.Integer(1)
        return sp.expand(sum(
            (-1) ** (j + 1) * matrix[indices[0], indices[j]]
            * recurse(indices[1:j] + indices[j + 1:])
            for j in range(1, len(indices))
        ))
    return recurse(tuple(range(matrix.rows)))


def matrix_zero(matrix: sp.Matrix) -> None:
    assert all(sp.cancel(value) == 0 for value in matrix), matrix


def source_integral(density: dict[int, sp.Expr], mask: int) -> sp.Expr:
    return product({mask: sp.Integer(1)}, density).get(255, sp.Integer(0))


def provenance() -> dict:
    manifest = json.loads((HERE / "source_provenance.json").read_text())
    assert manifest["input_commit"] == INPUT_COMMIT
    assert manifest["input_tree"] == INPUT_TREE
    checked = []
    for source in manifest["sources"]:
        data = (REPO / source["repository_path"]).read_bytes()
        assert len(data) == source["bytes"]
        assert sha256(data) == source["sha256"]
        assert git_blob(data) == source["git_blob"]
        checked.append(source)
    # The published manifest binds the freshly fetched immutable tree. When the
    # local fetch is available, replay its lookup as well; no network is needed.
    tree_path = REPO.parent / "publication_conditional" / "base_tree.json"
    if tree_path.exists():
        fetched = json.loads(tree_path.read_text())
        assert fetched["sha"] == INPUT_TREE and not fetched["truncated"]
        lookup = {entry["path"]: entry for entry in fetched["tree"]}
        for source in checked:
            assert lookup[source["repository_path"]]["sha"] == source["git_blob"]
    return {
        "input_commit": INPUT_COMMIT,
        "input_tree": INPUT_TREE,
        "source_count": len(checked),
        "sources": checked,
        "manifest_sha256": sha256((HERE / "source_provenance.json").read_bytes()),
    }


def complete_mass_polynomial() -> dict:
    mass, mass_minus, mass_plus = sp.symbols("mass mass_minus mass_plus")
    delta = mass_plus - mass_minus
    base = sp.diag(*[sp.Matrix([[0, 1], [-1, 0]]) for _ in range(4)])
    change = sp.eye(8)
    for row in range(7):
        change[row, row + 1] = 1
    change[0, 3] = -1
    change[1, 5] = 2
    change[2, 7] = -1
    charge = change.T * base * change
    skew = change.T * sp.diag(*[
        (mass + shift) * sp.Matrix([[0, 1], [-1, 0]])
        for shift in range(4)
    ]) * change
    assert charge.det() == 1 and pfaffian(charge) == 1
    wilson_fixture = charge.inv() * skew
    matrix_zero(sp.diff(wilson_fixture, mass) - sp.eye(8))

    quadratic = {
        (1 << row) | (1 << col): -skew[row, col]
        for row in range(8) for col in range(row + 1, 8)
        if skew[row, col] != 0
    }
    scalar = {
        (1 << row) | (1 << col): charge[row, col]
        for row in range(8) for col in range(row + 1, 8)
        if charge[row, col] != 0
    }
    density = exponential(quadratic)
    vacuum_pfaffian = pfaffian(skew)
    assert sp.expand(density[255] - vacuum_pfaffian) == 0
    assert sp.factor(vacuum_pfaffian) == mass * (mass + 1) * (mass + 2) * (mass + 3)

    scalar_densities = [density]
    for _ in range(4):
        scalar_densities.append(product(scalar_densities[-1], scalar))
    assert product(scalar_densities[-1], scalar) == {}
    masks = [mask for mask in range(256) if mask.bit_count() % 2 == 0]
    degrees = {degree: 0 for degree in range(0, 9, 2)}
    mass_identity_checks = 0
    derivative_identity_checks = 0
    singular_nonzero = {degree: 0 for degree in range(0, 9, 2)}
    all_responses = {}
    for mask in masks:
        degrees[mask.bit_count()] += 1
        moments = [source_integral(row, mask) for row in scalar_densities]
        all_responses[mask] = moments[0]
        at_plus = moments[0].subs(mass, mass_plus)
        at_minus = moments[0].subs(mass, mass_minus)
        shifted = sum(
            (-delta) ** degree / math.factorial(degree)
            * moments[degree].subs(mass, mass_minus)
            for degree in range(5)
        )
        assert sp.expand(at_plus - shifted) == 0
        finite_difference = -sum(
            (-delta) ** (degree - 1) / math.factorial(degree)
            * moments[degree].subs(mass, mass_minus)
            for degree in range(1, 5)
        )
        assert sp.expand(at_plus - at_minus - delta * finite_difference) == 0
        mass_identity_checks += 2
        for degree in range(5):
            assert sp.expand(
                moments[degree] - (-1) ** degree
                * sp.diff(moments[0], mass, degree)
            ) == 0
            derivative_identity_checks += 1
        if moments[0].subs(mass, 0) != 0:
            singular_nonzero[mask.bit_count()] += 1

    # Independent full two-field coefficient from the Berezin integrals.
    two_field = sp.zeros(8)
    for row in range(8):
        for col in range(row + 1, 8):
            two_field[row, col] = all_responses[(1 << row) | (1 << col)]
            two_field[col, row] = -two_field[row, col]
    coefficient = sp.simplify(two_field * charge)
    matrix_zero(wilson_fixture * coefficient - vacuum_pfaffian * sp.eye(8))
    matrix_zero(coefficient * wilson_fixture - vacuum_pfaffian * sp.eye(8))
    plus_coefficient = coefficient.subs(mass, mass_plus)
    minus_coefficient = coefficient.subs(mass, mass_minus)
    plus_pfaffian = vacuum_pfaffian.subs(mass, mass_plus)
    minus_pfaffian = vacuum_pfaffian.subs(mass, mass_minus)
    matrix_zero(
        minus_pfaffian * plus_coefficient
        - plus_pfaffian * minus_coefficient
        + delta * plus_coefficient * minus_coefficient
    )

    # Both endpoints lie in the original numerical cap. This is only an
    # algebra fixture, with an exact kernel at the intervening mass zero.
    lower = -sp.Rational(1, 2592)
    upper = sp.Rational(1, 2592)
    plus_inverse = wilson_fixture.subs(mass, upper).inv()
    minus_inverse = wilson_fixture.subs(mass, lower).inv()
    plus_density = vacuum_pfaffian.subs(mass, upper)
    minus_density = vacuum_pfaffian.subs(mass, lower)
    exact_difference = (
        coefficient.subs(mass, upper) - coefficient.subs(mass, lower)
    ) / (upper - lower)
    density_difference = (
        (plus_density - minus_density) / (upper - lower)
        * (plus_inverse + minus_inverse) / 2
    )
    propagated_difference = (
        -(plus_density + minus_density) * plus_inverse * minus_inverse / 2
    )
    matrix_zero(exact_difference - density_difference - propagated_difference)
    assert density_difference != sp.zeros(8)
    assert propagated_difference != sp.zeros(8)
    assert exact_difference != propagated_difference
    assert exact_difference != density_difference

    # No inverse is used here: the complete polynomial is evaluated at an
    # actual kernel endpoint and remains nonzero in all source degrees.
    assert skew.subs(mass, 0).rank() == 6
    assert vacuum_pfaffian.subs(mass, 0) == 0
    assert coefficient.subs(mass, 0) != sp.zeros(8)
    for degree in (2, 4, 6, 8):
        assert singular_nonzero[degree] > 0

    return {
        "fixture": "complete eight-generator affine antisymmetric pencil",
        "fixture_is_not_a_physical_lattice_replacement": True,
        "all_even_monomials": len(masks),
        "source_degree_counts": {str(k): v for k, v in degrees.items()},
        "mass_shift_and_difference_identities": mass_identity_checks,
        "full_scalar_insertion_derivative_identities": derivative_identity_checks,
        "all_cofactor_matrix_entries_verified": 64,
        "kernel_mass": "0",
        "kernel_rank": 6,
        "vacuum_pfaffian_at_kernel": "0",
        "nonzero_source_coefficients_at_kernel":
            {str(k): v for k, v in singular_nonzero.items()},
        "nonsingular_chart_test_masses": [str(lower), str(upper)],
        "density_difference_is_required": True,
        "propagated_resolvent_difference_is_required": True,
        "physical_signed_mass_comparison_established": False,
    }


def signed_products_and_normalization() -> dict:
    mass_minus, mass_plus = sp.symbols("mass_minus mass_plus")
    delta = mass_plus - mass_minus
    minus = sp.symbols("electric1Uminus electric2Uminus magnetic1Uminus magnetic2Uminus "
                       "electric1Vminus electric2Vminus magnetic1Vminus magnetic2Vminus")
    plus = sp.symbols("electric1Uplus electric2Uplus magnetic1Uplus magnetic2Uplus "
                      "electric1Vplus electric2Vplus magnetic1Vplus magnetic2Vplus")
    # Each pair is a whole complete source readout. U and V stay independent.
    product_rows = ((0, 6, 1), (1, 7, -1), (4, 2, -1), (5, 3, 1))
    complete_minus = sum(sign * minus[left] * minus[right]
                         for left, right, sign in product_rows)
    complete_plus = sum(sign * plus[left] * plus[right]
                        for left, right, sign in product_rows)
    terms = []
    for left, right, sign in product_rows:
        terms.extend([
            sign * (plus[left] - minus[left]) * (plus[right] + minus[right]),
            sign * (plus[left] + minus[left]) * (plus[right] - minus[right]),
        ])
    residual = sp.expand(
        (complete_plus - complete_minus) / 2 - sum(terms) / 4
    )
    assert residual == 0
    mutation_checks = []
    for index in range(8):
        mutated = sp.expand(
            (complete_plus - complete_minus) / 2
            - sum(term for j, term in enumerate(terms) if j != index) / 4
        )
        assert mutated != 0
        mutation_checks.append(index + 1)

    # Two normalized endpoint laws and their exact denominator response.
    pminus, pplus, hminus, hplus = sp.symbols(
        "Pminus Pplus currentminus currentplus", nonzero=True)
    left = (pplus / hplus ** 2 - pminus / hminus ** 2) / delta
    first = (
        (hplus ** 2 + hminus ** 2)
        * (pplus - pminus) / (2 * hplus ** 2 * hminus ** 2 * delta)
    )
    last = (
        -(pplus + pminus) * (hplus + hminus) * (hplus - hminus)
        / (2 * hplus ** 2 * hminus ** 2 * delta)
    )
    assert sp.cancel(left - first - last) == 0
    assert sp.cancel(left - first) != 0

    # The same-mass normalization contact has the sign in equation (11).
    mass = sp.symbols("mass")
    numerator = sp.Function("P")(mass)
    current = sp.Function("current")(mass)
    numerator_sigma, current_sigma = sp.symbols("numerator_sigma current_sigma")
    derivative = sp.diff(numerator / current ** 2, mass).subs({
        sp.diff(numerator, mass): -numerator_sigma,
        sp.diff(current, mass): -current_sigma,
    })
    assert sp.cancel(
        derivative + numerator_sigma / current ** 2
        - 2 * numerator * current_sigma / current ** 3
    ) == 0

    # A positive difference is insufficient to anchor the signs.
    assert sp.Rational(3, 5) - sp.Rational(2, 5) > 0
    assert sp.Rational(3, 5) * sp.Rational(2, 5) > 0
    return {
        "complete_source_products": 4,
        "retained_endpoint_mass_response_terms": 8,
        "center_factor": "1/2",
        "polarized_mass_difference_factor": "1/4",
        "independent_histories": ["U", "V"],
        "omitting_any_response_term_fails": mutation_checks,
        "actual_current_denominator_difference_retained": True,
        "same_mass_normalization_contact_sign_verified": True,
        "one_absolute_endpoint_anchor_still_required": True,
    }


def scalar_ward_contact() -> dict:
    mass, mass_minus, mass_plus = sp.symbols("mass mass_minus mass_plus")
    delta = mass_plus - mass_minus
    current_coeffs = sp.symbols("current0:4")
    source_coeffs = sp.symbols("source0:4")
    current = sum(current_coeffs[j] * mass ** j for j in range(4))
    source = sum(source_coeffs[j] * mass ** j for j in range(4))
    defect = -source - mass * current
    for degree in range(5):
        left = (
            (-1) ** degree * sp.diff(source, mass, degree)
            + (-1) ** degree * sp.diff(defect, mass, degree)
            + mass * (-1) ** degree * sp.diff(current, mass, degree)
        )
        right = (0 if degree == 0 else degree * (-1) ** (degree - 1)
                 * sp.diff(current, mass, degree - 1))
        assert sp.expand(left - right) == 0
    finite_contacts = sum(
        (-delta) ** degree / math.factorial(degree)
        * degree * (-1) ** (degree - 1)
        * sp.diff(current, mass, degree - 1).subs(mass, mass_minus)
        for degree in range(1, 5)
    )
    assert sp.expand(finite_contacts + delta * current.subs(mass, mass_plus)) == 0
    shifted_ward = (
        source.subs(mass, mass_plus) + defect.subs(mass, mass_plus)
        + mass_minus * current.subs(mass, mass_plus)
    )
    assert sp.expand(shifted_ward - finite_contacts) == 0
    assert sp.expand(shifted_ward) != 0

    # Differentiating the full longitudinal Ward row cancels the bare W term.
    c1, c2, dc1, dc2, tau1, tau2 = [
        sp.Function(name)(mass) for name in ("c1", "c2", "dc1", "dc2", "tau1", "tau2")
    ]
    s1, s2 = dc2 - 2 * tau1, dc1 - 2 * tau2
    b1, b2 = -s1 - mass * c1, -s2 - mass * c2
    wronskian = c1 * dc1 - c2 * dc2
    longitudinal = mass * wronskian + dc1 * b1 - dc2 * b2
    numerator = dc1 * tau1 - dc2 * tau2
    assert sp.expand(longitudinal - 2 * numerator) == 0
    assert sp.expand(sp.diff(longitudinal, mass) - 2 * sp.diff(numerator, mass)) == 0
    return {
        "all_scalar_contacts_checked": 5,
        "finite_mass_shift_contact": "-(mass_plus-mass_minus)*current(mass_plus)",
        "fixed_gauge_Ward_identity_assumed": False,
        "bare_Wronskian_slope_cancels": True,
        "cubic_Ward_coefficients_not_removed": True,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    result = {
        "schema": "b08-complete-two-mass-center-resolvent-v1",
        "author": "ChatGPT, GPT-6 Astra Pro, /root/mass_difference",
        "source_provenance": provenance(),
        "joined_exact_method_groups": 1,
        "complete_polynomial_mass_comparison": complete_mass_polynomial(),
        "complete_center_and_normalization": signed_products_and_normalization(),
        "finite_scalar_Ward_contact": scalar_ward_contact(),
        "proof_sha256": sha256(PROOF.read_bytes()),
        "verifier_sha256": sha256(Path(__file__).read_bytes()),
        "physical_scope": {
            "beta_N": "4 log N",
            "both_electric_boundaries": True,
            "both_thermal_arcs": True,
            "both_independent_histories": True,
            "all_momenta_and_both_spatial_parities": True,
            "full_oriented_Pfaffian_and_source_contacts": True,
            "history_gap_square_mismatch_with_gamma_zero_weight": True,
            "actual_current_denominator": "(Z_N c_2)^2",
            "actual_signed_endpoint_anchor": False,
            "actual_signed_mass_comparison": False,
            "actual_current_relative_covariance_bound": False,
            "determinant_margin_on_numerator_zero_set": False,
            "original_admissible_small_ratio_sequence": False,
            "score": "1011/25=40.44",
            "direct_Ward_modified": False,
            "ledger_modified": False,
        },
    }
    if args.write_receipt:
        RECEIPT.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
        print(json.dumps({"status": "receipt_written", "joined_exact_method_groups": 1,
                          "physical_signed_mass_comparison": False}))
    else:
        assert json.loads(RECEIPT.read_text()) == result
        print(json.dumps({"status": "exact_receipt_matches", "joined_exact_method_groups": 1,
                          "physical_signed_mass_comparison": False}))


if __name__ == "__main__":
    main()

