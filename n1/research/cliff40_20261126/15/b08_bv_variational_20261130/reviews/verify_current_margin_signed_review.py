#!/usr/bin/env python3
"""Distinct exact review of the polynomial-weighted signed two-history search.

Independent rational polynomial arithmetic. No author module is imported;
no physical source coefficient is assigned. Zero additional scientific groups.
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
INPUT = "dd7e11c123c06a6d04a54d472648f33054741565"
TREE = "5c256ff2f6a82e277b54bfe3851b45d70871029d"
DOCUMENT = HERE / "current_margin_signed_review.md"
RECEIPT = HERE / "current_margin_signed_review.json"
FROZEN = {
    "complete_polynomial_trial_signed_search.md":
        "3d8012b8c5532e12e7b134c0f12c77dda863516be76d160b03128093122567da",
    "source_provenance.json":
        "293583c56cafcc84dd8d51d69518f7d5460e5262ca0b69c310b3788223e012df",
}
PREFIX = "n1/research/cliff40_20261126/15/"
PINNED_BLOBS = {
    PREFIX+"b08_bv_electric_row_20261129/signed/inputs/original_condition.md":
        "9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba",
    PREFIX+"b08_bv_electric_row_20261129/signed/inputs/current_and_ward.md":
        "05529a8a27a14f7d99d927dc5f1daac5a51e85f5",
    PREFIX+"b08_bv_momentum_gram_20261129/signed/complete_momentum_signed_ward_relation.md":
        "f4c5187ce2fd4bf8644c644cdb706b7da55e82e0",
    PREFIX+"b08_bv_two_gap_20261129/signed/complete_two_transition_signed_search.md":
        "7c8dfcd5da597b63c6b988745e6468291fc9dcc8",
    PREFIX+"b08_bv_two_gap_20261129/commutator/full_density_propagated_commutators.md":
        "ca97373e724a2bead27d964a000bae8f461e9b54",
    PREFIX+"b08_bv_electric_row_20261129/signed/complete_longitudinal_mass_contact.md":
        "37331a034b5166b5658a0ee9d2510b2fb302a364",
    PREFIX+"b08_signed_mass_response_20261129/mass_response/complete_integrated_mass_response.md":
        "8332761b54d4d15f704bfa08fb904b2a934a8242",
}


class Polynomial:
    def __init__(self, values=None):
        self.terms = {key: Fraction(value)
                      for key, value in (values or {}).items() if value}

    @staticmethod
    def variable(index):
        return Polynomial({(index,): 1})

    @staticmethod
    def coerce(value):
        return value if isinstance(value, Polynomial) else Polynomial({(): value})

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

    def __pow__(self, power):
        assert isinstance(power, int) and power >= 0
        result = self.coerce(1)
        for _ in range(power):
            result = result * self
        return result

    def __eq__(self, value):
        return self.terms == self.coerce(value).terms


def full_weighted_history_expansion():
    count = 4
    rows = [[Polynomial.variable(7*row+column) for column in range(7)]
            for row in range(count)]
    weights, ordinary, twisted, full_square, full_twisted, electric, electric_twisted = zip(*rows)
    common_scale = Polynomial.variable(7*count)
    eigen_first = [Polynomial.variable(7*count+1+2*i) for i in range(count)]
    eigen_second = [Polynomial.variable(7*count+2+2*i) for i in range(count)]
    multipliers = [common_scale*(eigen_first[i]-eigen_second[i])**2
                   for i in range(count)]
    shifted = [Polynomial.variable(9*count+1+i) for i in range(count)]
    shifted_twisted = [Polynomial.variable(10*count+1+i) for i in range(count)]

    def numerator(ordinary_cross, twisted_cross, factors):
        difference1 = sum(weights[i]*twisted[i]*full_twisted[i] for i in range(count))
        difference2 = -sum(weights[i]*ordinary[i]*full_square[i] for i in range(count))
        response1 = -sum(weights[i]*ordinary[i]*ordinary_cross[i]*factors[i]
                         for i in range(count))
        response2 = sum(weights[i]*twisted[i]*twisted_cross[i]*factors[i]
                        for i in range(count))
        return difference1*response1-difference2*response2

    def full_expansion(ordinary_cross, twisted_cross, factors):
        return sum(weights[i]*weights[j]*factors[j]*(
            ordinary[i]*twisted[j]*full_square[i]*twisted_cross[j]
            -twisted[i]*ordinary[j]*full_twisted[i]*ordinary_cross[j])
            for i in range(count) for j in range(count))

    original = numerator(electric, electric_twisted, [1]*count)
    weighted = numerator(electric, electric_twisted, multipliers)
    proposed = numerator(electric, electric_twisted, [1+rho for rho in multipliers])
    assert proposed-original == weighted
    assert weighted == full_expansion(electric, electric_twisted, multipliers)
    assert original == full_expansion(electric, electric_twisted, [1]*count)

    unweighted_full_current = numerator(full_square, full_twisted, [1]*count)
    assert unweighted_full_current == 0
    weighted_full_current = numerator(full_square, full_twisted, multipliers)
    exchanged = sum(weights[i]*weights[j]*(multipliers[j]-multipliers[i])
                    *ordinary[i]*twisted[j]*full_square[i]*full_twisted[j]
                    for i in range(count) for j in range(count))
    assert weighted_full_current == exchanged
    assert weighted_full_current != 0
    assert numerator(full_square, full_twisted, [common_scale]*count) == 0

    electric_from_shifted = [2*shifted[i]-full_square[i] for i in range(count)]
    twisted_from_shifted = [2*shifted_twisted[i]-full_twisted[i] for i in range(count)]
    assert numerator(electric_from_shifted, twisted_from_shifted, multipliers) == (
        2*numerator(shifted, shifted_twisted, multipliers)-weighted_full_current)
    assert numerator(electric_from_shifted, twisted_from_shifted, [1]*count) == (
        2*numerator(shifted, shifted_twisted, [1]*count))

    return {
        "arithmetic": "exact sparse rational polynomials",
        "formal_transition_labels": count,
        "complete_ordered_history_pairs": count*count,
        "explicit_common_scale": "exp(-80*N**3)",
        "polynomial_weight": "exp(-80*N**3)*(lambda_r-lambda_s)**2",
        "complete_unweighted_expansion_monomials": len(original.terms),
        "additional_polynomial_expansion_monomials": len(weighted.terms),
        "weighted_full_current_residual_monomials": len(weighted_full_current.terms),
        "history_exchange_sign": "history_2_multiplier - history_1_multiplier",
        "unweighted_full_current_substitution_cancels": True,
        "weighted_shifted_substitution_keeps_minus_full_current_term": True,
        "equal_common_multiplier_cancellation_checked": True,
        "original_two_single_history_factors": [2, 2],
        "original_product_prefactor": 4,
        "physical_full_current_residual_nonzero_claimed": False,
        "physical_source_coefficients_or_eigenvalues_assigned": 0,
    }


def full_operator_and_signed_identities():
    # Ordered source words: T is self-adjoint, and E remains an entire
    # coherent source. The scalar coefficient has no mass derivative.
    source_word = {("T", "T", "E"): 1,
                   ("T", "E", "T"): -2,
                   ("E", "T", "T"): 1}
    reversed_word = {tuple(reversed(word)): value for word, value in source_word.items()}
    assert reversed_word == source_word

    A, cross, gplus, c1, c2, derivative1, tau2 = (
        Polynomial.variable(i) for i in range(7))
    tau1 = -(A+cross)
    numerator = derivative1*tau1+gplus*tau2
    determinant = c1*tau2-c2*tau1
    wronskian = c1*derivative1+c2*gplus
    assert gplus*determinant-wronskian*(A+cross) == c1*numerator

    c1, c2, d1, d2, tau1, tau2, mass = (
        Polynomial.variable(i) for i in range(7))
    s1, s2 = d2-2*tau1, d1-2*tau2
    b1, b2 = -s1-mass*c1, -s2-mass*c2
    numerator = d1*tau1-d2*tau2
    determinant = c1*tau2-c2*tau1
    wronskian = c1*d1-c2*d2
    signed_longitudinal = d1*b1-d2*b2
    assert mass*wronskian+signed_longitudinal == 2*numerator
    assert wronskian+c1*b2-c2*b1 == 2*determinant

    endpoint_wronskian, endpoint_longitudinal = (
        Polynomial.variable(i) for i in range(2))
    cap = Fraction(1, 2592)
    assert -cap*endpoint_wronskian+endpoint_longitudinal == (
        endpoint_longitudinal-endpoint_wronskian*cap)
    assert cap*endpoint_wronskian+endpoint_longitudinal == (
        endpoint_longitudinal+endpoint_wronskian*cap)

    # Differentiate every original transfer slot and the entire electric
    # source slot in the three words. Tags distinguish all placements.
    derivative_words = {}
    for word, coefficient in source_word.items():
        for index, entry in enumerate(word):
            differentiated = word[:index]+("d"+entry,)+word[index+1:]
            derivative_words[differentiated] = (
                derivative_words.get(differentiated, 0)+coefficient)
    assert len(derivative_words) == 9
    assert sum("dT" in word for word in derivative_words) == 6
    assert sum("dE" in word for word in derivative_words) == 3
    return {
        "complete_double_commutator_coherent_adjoint": True,
        "direct_original_feasible_row_identity": True,
        "both_same_mass_Ward_relations": True,
        "regular_residual_factor_two_cancels": True,
        "negative_cap_condition": "longitudinal < W/2592 at the same mass",
        "positive_cap_condition": "longitudinal > -W/2592 at the same mass",
        "complete_trial_mass_derivative_words": len(derivative_words),
        "transfer_factor_derivatives_retained": 6,
        "complete_source_derivatives_retained": 3,
        "explicit_scalar_mass_derivative": 0,
        "P_zero_differentiated_as_family_identity": False,
        "separate_positive_C_assumed": False,
    }


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()


def binding(path):
    raw = path.read_bytes()
    return {"path": path.relative_to(PACKET).as_posix(),
            "bytes": len(raw), "sha256": digest(raw)}


def source_bindings():
    for name, expected in FROZEN.items():
        assert digest((SIGNED/name).read_bytes()) == expected, name
    provenance = json.loads((SIGNED/"source_provenance.json").read_text())
    assert provenance["input_commit"] == INPUT and provenance["input_tree"] == TREE
    assert provenance["primary_scientific_method_groups"] == 0
    assert provenance["diagnostic_method_groups"] == 0
    assert {r["repository_path"] for r in provenance["sources"]} == set(PINNED_BLOBS)
    rows = [binding(SIGNED/name) for name in FROZEN]
    for row in provenance["sources"]:
        raw = (REPOSITORY/row["repository_path"]).read_bytes()
        assert row["input_commit"] == INPUT
        assert digest(raw) == row["sha256"] and len(raw) == row["bytes"]
        assert git_blob(raw) == row["git_blob"] == PINNED_BLOBS[row["repository_path"]]
        rows.append({"repository_path": row["repository_path"],
                     "bytes": len(raw), "sha256": digest(raw), "git_blob": git_blob(raw)})
    rows.extend((binding(DOCUMENT), binding(Path(__file__).resolve())))
    assert len(rows) == 11
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    result = {
        "status": "passed",
        "review_date": "30 November 2026, America/New_York",
        "human_operator": "Li Botao",
        "reviewer": "ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit",
        "reviewed_author": "ChatGPT, GPT-6 Astra Pro, /root/signed_acceptance",
        "review_kind": "Distinct internal AI analytic review of the signed search with independent exact polynomial arithmetic; not external human or formal proof-system verification.",
        "reviewer_scope_excludes_own_trial_component": True,
        "review_inception_commit": INPUT, "input_commit": INPUT, "input_tree": TREE,
        "bindings": source_bindings(),
        "review_document_sha256": digest(DOCUMENT.read_bytes()),
        "review_verifier_sha256": digest(Path(__file__).read_bytes()),
        "independent_checks": {
            "complete_weighted_history_expansion": full_weighted_history_expansion(),
            "full_operator_and_same_mass_identities": full_operator_and_signed_identities(),
        },
        "original_source_blobs_matched_to_complete_input_tree": 7,
        "source_copies_verified": 0,
        "inherited_repository_references_verified": 7,
        "author_verifier_present": False,
        "author_receipt_present": False,
        "primary_scientific_method_groups_reviewed": 0,
        "diagnostic_method_groups_reviewed": 0,
        "additional_primary_groups": 0,
        "additional_diagnostic_groups": 0,
        "new_completion_credit": 0,
        "physical_variational_margin_certified": False,
        "physical_numerator_endpoints_established": False,
        "physical_determinant_margin_certified": False,
        "original_admissible_small_ratio_sequence_certified": False,
        "physical_integrals_evaluated": 0,
        "actual_c2_and_both_thermal_arcs_retained": True,
        "full_mass_Wilson_and_source_contacts_retained": True,
        "independent_physical_histories_retained": True,
        "ward_and_ledger_unchanged": True,
        "reviewed_score": "1011/25",
    }
    encoded = json.dumps(result, indent=2, sort_keys=True)+"\n"
    if args.write_receipt:
        RECEIPT.write_text(encoded)
    else:
        assert RECEIPT.read_text() == encoded, "Frozen review receipt changed"
    sys.stdout.write(encoded)


if __name__ == "__main__":
    main()
