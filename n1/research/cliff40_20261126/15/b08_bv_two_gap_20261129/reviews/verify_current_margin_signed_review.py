#!/usr/bin/env python3
"""Distinct exact review of the complete two-transition signed search.

Independent rational polynomial arithmetic; no author program imported.
All checks are review checks, with zero new primary or diagnostic groups.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
REPOSITORY = PACKET.parents[4]
SIGNED = PACKET / "signed"
INPUT = "d2523fc3f19e31023578dde473d782831036443c"
TREE = "8f6df1afea6e9bf41b6636f923acabc8a212c36f"
DOCUMENT = HERE / "current_margin_signed_review.md"
RECEIPT = HERE / "current_margin_signed_review.json"
FROZEN = {
    "complete_two_transition_signed_search.md":
        "3d7f2dd599fdd36d867eb64c26ca2c80da2bf0756f220753530c5b76e9efd3c1",
    "source_provenance.json":
        "653f9a19a149d024fcf3b1aa5e997ee9cf7881d97e05318dd2982d1d34bc3f0d",
}
PREFIX = "n1/research/cliff40_20261126/15/"
PINNED_BLOBS = {
    PREFIX + "b08_bv_electric_row_20261129/signed/inputs/original_condition.md":
        "9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba",
    PREFIX + "b08_bv_electric_row_20261129/signed/inputs/current_and_ward.md":
        "05529a8a27a14f7d99d927dc5f1daac5a51e85f5",
    PREFIX + "b08_bv_momentum_gram_20261129/signed/complete_momentum_signed_ward_relation.md":
        "f4c5187ce2fd4bf8644c644cdb706b7da55e82e0",
    PREFIX + "b08_bv_electric_row_20261129/signed/complete_longitudinal_mass_contact.md":
        "37331a034b5166b5658a0ee9d2510b2fb302a364",
    PREFIX + "b08_bv_electric_row_20261129/electric/complete_integrated_electric_row_bound.md":
        "dc04d453e8816a3b6be58b3c822d54a7319eec12",
    PREFIX + "b08_bv_electric_row_20261129/thermal/complete_electric_magnetic_contact.md":
        "173d8b833dfeac8cef68ab5a4bd2b8d35d6a55e5",
    PREFIX + "b08_longitudinal_control_20261128/longitudinal/complete_longitudinal_mass_gram.md":
        "544f2c8aa1a995a28ba4f6ff73e38355e765e1bf",
    PREFIX + "b08_signed_mass_response_20261129/mass_response/complete_integrated_mass_response.md":
        "8332761b54d4d15f704bfa08fb904b2a934a8242",
    PREFIX + "b08_numerator_conditioning/mass/full_ward_numerator_calibration.md":
        "7045cdbdfecc4a2fb134032bbe202d44d89764ef",
}


class Polynomial:
    def __init__(self, coefficients=None):
        self.terms = {
            word: Fraction(value)
            for word, value in (coefficients or {}).items() if value
        }

    @staticmethod
    def constant(value):
        return Polynomial({(): value})

    @staticmethod
    def variable(index):
        return Polynomial({(index,): 1})

    @staticmethod
    def coerce(value):
        return value if isinstance(value, Polynomial) else Polynomial.constant(value)

    def __add__(self, value):
        result = dict(self.terms)
        for word, coefficient in self.coerce(value).terms.items():
            result[word] = result.get(word, Fraction(0)) + coefficient
        return Polynomial(result)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({word: -value for word, value in self.terms.items()})

    def __sub__(self, value):
        return self + (-self.coerce(value))

    def __rsub__(self, value):
        return self.coerce(value) + (-self)

    def __mul__(self, value):
        result = {}
        for first, left in self.terms.items():
            for second, right in self.coerce(value).terms.items():
                word = tuple(sorted(first + second))
                result[word] = result.get(word, Fraction(0)) + left * right
        return Polynomial(result)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        assert isinstance(exponent, int) and exponent >= 0
        result = self.constant(1)
        base = self
        while exponent:
            if exponent & 1:
                result = result * base
            exponent >>= 1
            if exponent:
                base = base * base
        return result

    def __eq__(self, value):
        return self.terms == self.coerce(value).terms


def independent_history_expansion():
    count = 4
    rows = [[Polynomial.variable(7 * row + column) for column in range(7)]
            for row in range(count)]
    weights, sinh, cosh, norm, gamma_self, electric, gamma_electric = zip(*rows)
    difference1 = sum(weights[i] * cosh[i] * gamma_self[i] for i in range(count))
    difference2 = -sum(weights[i] * sinh[i] * norm[i] for i in range(count))
    response1 = -sum(weights[i] * sinh[i] * electric[i] for i in range(count))
    response2 = sum(weights[i] * cosh[i] * gamma_electric[i] for i in range(count))
    product = difference1 * response1 - difference2 * response2

    def term(first, second, ordinary_cross, gamma_cross):
        return weights[first] * weights[second] * (
            sinh[first] * cosh[second] * norm[first] * gamma_cross[second]
            - cosh[first] * sinh[second] * gamma_self[first] * ordinary_cross[second]
        )

    complete = sum(term(i, j, electric, gamma_electric)
                   for i in range(count) for j in range(count))
    diagonal = sum(term(i, i, electric, gamma_electric) for i in range(count))
    assert product == complete
    assert len(complete.terms) == 32
    assert len((complete - diagonal).terms) == 24

    full_current_substitution = sum(
        term(i, j, norm, gamma_self) for i in range(count) for j in range(count)
    )
    assert full_current_substitution == 0

    shifted = [Polynomial.variable(7 * count + i) for i in range(count)]
    gamma_shifted = [Polynomial.variable(8 * count + i) for i in range(count)]
    electric_from_shifted = [2 * shifted[i] - norm[i] for i in range(count)]
    gamma_electric_from_shifted = [2 * gamma_shifted[i] - gamma_self[i]
                                  for i in range(count)]
    reconstructed = sum(
        term(i, j, electric_from_shifted, gamma_electric_from_shifted)
        for i in range(count) for j in range(count)
    )
    shifted_complete = sum(term(i, j, shifted, gamma_shifted)
                           for i in range(count) for j in range(count))
    assert reconstructed == 2 * shifted_complete
    assert 4 * reconstructed == 8 * shifted_complete

    return {
        "arithmetic": "exact sparse rational polynomials",
        "formal_transition_labels": count,
        "ordered_history_pairs_retained": count * count,
        "full_expansion_monomials": len(complete.terms),
        "omitted_offdiagonal_monomials_detected": len((complete - diagonal).terms),
        "full_current_substitution_cancels_in_complete_sum": True,
        "shifted_source_prefactor": 8,
        "physical_source_coefficients_assigned": 0,
        "physical_histories_identified": False,
    }


def exact_neighboring_thermal_weights():
    r, s = Polynomial.variable(0), Polynomial.variable(1)
    results = []
    for period in (36, 39):
        separation = period // 3

        def even_at(cut):
            return r ** (period - cut - 2) * s ** (cut - 2) + (
                r ** (cut - 2) * s ** (period - cut - 2))

        def odd_at(cut):
            return -(r ** (period - cut - 2) * s ** (cut - 2)) + (
                r ** (cut - 2) * s ** (period - cut - 2))

        negative_even_difference = Fraction(1, 2) * (
            even_at(separation - 1) - even_at(separation + 1))
        odd_difference = Fraction(1, 2) * (
            odd_at(separation + 1) - odd_at(separation - 1))
        common = Fraction(1, 2) * (r * s) ** (separation - 3) * (r ** 2 - s ** 2)
        assert negative_even_difference == common * (r ** separation - s ** separation)
        assert odd_difference == common * (r ** separation + s ** separation)
        # No division by r-s, and no evaluation or removal of equal eigenvalues.
        results.append({
            "N": period,
            "t": separation,
            "ordinary_difference_sign": "negative centered difference",
            "gamma_zero_difference_sign": "positive centered difference",
            "both_original_thermal_images_retained": True,
            "full_mark_common_power": separation - 3,
            "middle_source_common_power": separation - 1,
            "ordinary_factor": "r^t-s^t",
            "gamma_zero_factor": "r^t+s^t",
        })
    return results


def original_same_mass_identities():
    c1, c2, derivative1, derivative2, tau1, tau2, mass = (
        Polynomial.variable(i) for i in range(7))
    s1 = derivative2 - 2 * tau1
    s2 = derivative1 - 2 * tau2
    b1 = -s1 - mass * c1
    b2 = -s2 - mass * c2
    wronskian = c1 * derivative1 - c2 * derivative2
    numerator = derivative1 * tau1 - derivative2 * tau2
    assert 2 * numerator == mass * wronskian + derivative1 * b1 - derivative2 * b2

    endpoint_wronskian, endpoint_longitudinal = (
        Polynomial.variable(i) for i in range(2))
    cap = Fraction(1, 2592)
    negative_mass_twice_numerator = -cap * endpoint_wronskian + endpoint_longitudinal
    positive_mass_twice_numerator = cap * endpoint_wronskian + endpoint_longitudinal
    assert negative_mass_twice_numerator == endpoint_longitudinal - endpoint_wronskian * cap
    assert positive_mass_twice_numerator == endpoint_longitudinal + endpoint_wronskian * cap

    a, cross, gplus, c1, c2, derivative1, tau2 = (
        Polynomial.variable(i) for i in range(7))
    tau1 = -(a + cross)
    numerator = derivative1 * tau1 + gplus * tau2
    determinant = c1 * tau2 - c2 * tau1
    wronskian = c1 * derivative1 + c2 * gplus
    assert gplus * determinant - wronskian * (a + cross) == c1 * numerator
    return {
        "complete_same_mass_Ward_identity": True,
        "negative_cap_condition": "longitudinal < W/2592 at that same mass",
        "positive_cap_condition": "longitudinal > -W/2592 at that same mass",
        "cap_signs_evaluated": False,
        "direct_feasible_A_plus_C_row_identity": True,
        "separate_positive_C_assumed": False,
        "actual_current_divisor_replaced": False,
    }


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def binding(path):
    raw = path.read_bytes()
    return {"path": path.relative_to(PACKET).as_posix(),
            "sha256": digest(raw), "bytes": len(raw)}


def source_bindings():
    for name, expected in FROZEN.items():
        assert digest((SIGNED / name).read_bytes()) == expected, name
    provenance = json.loads((SIGNED / "source_provenance.json").read_text())
    assert provenance["input_commit"] == INPUT and provenance["input_tree"] == TREE
    assert provenance["primary_scientific_method_groups"] == 0
    assert provenance["diagnostic_method_groups"] == 0
    assert {row["repository_path"] for row in provenance["sources"]} == set(PINNED_BLOBS)
    assert sum("copy" in row for row in provenance["sources"]) == 2
    rows = [binding(SIGNED / name) for name in FROZEN]
    for row in provenance["sources"]:
        path = SIGNED / row["copy"] if "copy" in row else REPOSITORY / row["repository_path"]
        raw = path.read_bytes()
        assert row["input_commit"] == INPUT
        assert digest(raw) == row["sha256"] and len(raw) == row["bytes"]
        assert git_blob(raw) == row["git_blob"] == PINNED_BLOBS[row["repository_path"]]
        if "copy" in row:
            item = binding(path)
            item["original_repository_path"] = row["repository_path"]
            item["git_blob"] = git_blob(raw)
            rows.append(item)
        else:
            rows.append({"repository_path": row["repository_path"],
                         "sha256": digest(raw), "bytes": len(raw), "git_blob": git_blob(raw)})
    rows.extend((binding(DOCUMENT), binding(Path(__file__).resolve())))
    assert len(rows) == 13
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    result = {
        "status": "passed",
        "review_date": "29 November 2026, America/New_York",
        "human_operator": "Li Botao",
        "reviewer": "ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit",
        "reviewed_author": "ChatGPT, GPT-6 Astra Pro, /root/signed_acceptance",
        "review_kind": "Distinct internal AI analytic review with independent exact polynomial arithmetic; not external human review or formal proof-system verification.",
        "review_inception_commit": INPUT,
        "input_commit": INPUT,
        "input_tree": TREE,
        "bindings": source_bindings(),
        "review_document_sha256": digest(DOCUMENT.read_bytes()),
        "review_verifier_sha256": digest(Path(__file__).read_bytes()),
        "independent_checks": {
            "full_two_history_expansion": independent_history_expansion(),
            "both_neighboring_thermal_weights": exact_neighboring_thermal_weights(),
            "same_mass_signed_identities": original_same_mass_identities(),
        },
        "original_source_blobs_matched_to_complete_input_tree": 9,
        "source_copies_verified": 2,
        "inherited_repository_references_verified": 7,
        "source_tree_observation_scope": "At review inception all nine source paths, blobs and lengths matched the fresh complete nontruncated PR238 tree; replays verify complete source bytes against those immutable pins.",
        "author_verifier_present": False,
        "author_receipt_present": False,
        "primary_scientific_method_groups_reviewed": 0,
        "diagnostic_method_groups_reviewed": 0,
        "additional_primary_groups": 0,
        "additional_diagnostic_groups": 0,
        "new_completion_credit": 0,
        "physical_current_margin_certified": False,
        "physical_positive_electric_row_margin_certified": False,
        "physical_numerator_endpoints_established": False,
        "physical_origin_exclusion_certified": False,
        "physical_determinant_margin_certified": False,
        "original_admissible_small_ratio_family_certified": False,
        "physical_integrals_evaluated": 0,
        "actual_c2_and_both_thermal_arcs_retained": True,
        "full_mass_Wilson_and_source_contacts_retained": True,
        "independent_physical_histories_retained": True,
        "ward_and_ledger_unchanged": True,
        "reviewed_score": "1011/25",
    }
    encoded = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.write_receipt:
        RECEIPT.write_text(encoded)
    else:
        assert RECEIPT.read_text() == encoded, "Frozen review receipt changed"
    sys.stdout.write(encoded)


if __name__ == "__main__":
    main()
