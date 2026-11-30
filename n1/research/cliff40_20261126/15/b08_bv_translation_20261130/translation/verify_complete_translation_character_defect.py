#!/usr/bin/env python3
"""Exact replay of one joined full-source algebra calculation.

This script evaluates no physical Pfaffian coefficient, transfer spectrum,
Haar mean, numerator endpoint, determinant margin, or one-sided moment.
The indeterminates in the scalar algebra stand for the entire retained
source coefficients, never spinor components or selected physical states.

Default execution is read-only and compares the deterministic record with
the frozen receipt.  Only --write-receipt changes that receipt.
Requires Python 3 and SymPy; no network access or external command is used.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
ROOT = next(parent for parent in HERE.parents if (parent / "n1/research").is_dir())
RECEIPT = HERE / "complete_translation_character_defect_receipt.json"
PROVENANCE = HERE / "source_provenance.json"
INPUT_COMMIT = "ad7f44f74b498d4f825d7c48bc909ede3d567cd9"
INPUT_TREE = "406608ae57689d37212ab279fb86d2860363c2db"


def binding(path: Path) -> dict:
    data = path.read_bytes()
    return {
        "repository_path": path.relative_to(ROOT).as_posix(),
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest(),
    }


def require_zero(expression, description: str) -> None:
    if sp.expand(expression) != 0:
        raise AssertionError(description)


def verify_whole_sources() -> list[dict]:
    provenance = json.loads(PROVENANCE.read_text())
    assert provenance["input_commit"] == INPUT_COMMIT
    assert provenance["input_tree"] == INPUT_TREE
    assert provenance["input_tree_leaves"] == 4615
    assert provenance["input_tree_directories_including_root"] == 750
    assert provenance["whole_source_files_bound_to_fresh_input_tree"] is True
    assert provenance["new_primary_method_groups"] == 1
    assert provenance["new_diagnostic_method_groups"] == 0
    assert provenance["new_completion_credit"] == 0
    assert provenance["physical_anchor_established"] is False
    result = []
    for source in provenance["sources"]:
        actual = binding(ROOT / source["repository_path"])
        assert actual == source, source["repository_path"]
        result.append(actual)
    assert len(result) == 7
    return result


def verify_all_characters(period: int) -> dict:
    """Every one-dimensional character, exactly in Q[z]/Phi_period(z).

    The proof applies the resulting one-dimensional sum in each of the
    three spatial directions.  No spatial-momentum coefficient of a
    physical source is assigned a value by this finite replay.
    """
    z = sp.Symbol("z")
    cyclotomic = sp.Poly(sp.cyclotomic_poly(period, z), z, domain=sp.ZZ)
    degree = cyclotomic.degree()
    root_powers = []
    for exponent in range(period):
        remainder = sp.Poly(z**exponent, z, domain=sp.ZZ).rem(cyclotomic)
        root_powers.append(tuple(int(remainder.nth(j)) for j in range(degree)))
    zero = (0,) * degree
    one = (1,) + (0,) * (degree - 1)

    def reduced(terms: list[tuple[int, int]]) -> tuple[int, ...]:
        cyclic = [0] * period
        for coefficient, exponent in terms:
            cyclic[exponent % period] += coefficient
        return tuple(
            sum(cyclic[exponent] * root_powers[exponent][j]
                for exponent in range(period))
            for j in range(degree)
        )

    character_sums = []
    alternating_sums = []
    for momentum in range(period):
        complete_sum = reduced([(1, momentum * x) for x in range(period)])
        expected = tuple(period * c for c in one) if momentum == 0 else zero
        assert complete_sum == expected, (period, momentum, "orthogonality")
        character_sums.append(complete_sum)
        alternating_sums.append(
            reduced([((-1)**x, momentum * x) for x in range(period)])
        )

    # Sink and probe carry two copies of the same character convention.
    # Their full source integral is zero unless the sum is trivial.
    for sink in range(period):
        for probe in range(period):
            expected_nonzero = (sink + probe) % period == 0
            assert (character_sums[(sink + probe) % period] != zero) == expected_nonzero

    # Histories have independent translations, hence independent charges.
    for first_charge in range(period):
        for second_charge in range(period):
            product = character_sums[first_charge][0] * character_sums[second_charge][0]
            assert product == (period**2 if first_charge == second_charge == 0 else 0)

    if period % 2 == 0:
        for momentum in range(period):
            expected = tuple(period * c for c in one) if momentum == period // 2 else zero
            assert alternating_sums[momentum] == expected
        assert character_sums[(period // 2 + period // 2) % period] != zero
        assert character_sums[period // 2] == zero
        support = [period // 2]
    else:
        for momentum in range(period):
            # (1 + z^p) sum_x (-1)^x z^(px) = 2 exactly.
            complete_terms = []
            for x in range(period):
                complete_terms.extend([
                    ((-1)**x, momentum * x),
                    ((-1)**x, momentum * (x + 1)),
                ])
            assert reduced(complete_terms) == tuple(2 * c for c in one)
            assert alternating_sums[momentum] != zero
            assert reduced([(1, 0), (1, momentum)]) != zero
        support = list(range(period))

    # Full inverse Fourier sum, without rational evaluation of roots.
    # sum_p sum_y (-1)^y z^(p(y-x)) = N (-1)^x.
    for x in range(period):
        reconstructed = reduced([
            ((-1)**y, momentum * (y - x))
            for momentum in range(period)
            for y in range(period)
        ])
        assert reconstructed == tuple(period * (-1)**x * c for c in one)

    return {
        "period": period,
        "cyclotomic_polynomial": str(cyclotomic.as_expr()),
        "all_character_sums_exact": True,
        "one_dimensional_characters_retained": period,
        "all_sink_probe_pairs_checked": period**2,
        "independent_history_charge_pairs_checked": period**2,
        "alternating_character_support": support,
        "alternating_inverse_fourier_exact_at_all_sites": True,
        "three_spatial_directions": "complete tensor product of the proved one-dimensional sums",
        "original_point_probe_fourier_factor": "1/N^3",
        "two_history_point_probe_fourier_factor": "1/N^6",
        "odd_period_weighted_source_factor": "8/N^6" if period % 2 else None,
        "physical_source_values_computed": False,
    }


def verify_reflected_insertions() -> dict:
    # These are the full even Grassmann insertions, which commute.
    wilson, scalar = sp.symbols("lambdaTCWlambda Sigma")
    require_zero(-8 * (2 * scalar) + wilson - (wilson - 16 * scalar),
                 "the two factors i and the constant eight must both remain")
    require_zero((wilson - 16 * scalar) - 16 * (-scalar) - wilson,
                 "the complete reflection must square to the identity on even insertions")

    # For 1 <= j <= k, divide Pascal's identity by the common nonzero
    # factorial factor.  Its numerator is the exact polynomial below.
    # The j=0 and j=k+1 coefficients and k=0 base are explicit in the proof.
    k, j = sp.symbols("k j", integer=True, nonnegative=True)
    require_zero((k - j + 1) + j - (k + 1), "general binomial induction step")
    assert sp.binomial(0, 0) == 1
    assert sp.binomial(k, 0) == 1
    assert sp.binomial(k, k) == 1

    h, ell = sp.symbols("h l", integer=True, nonnegative=True)
    require_zero((k - j) + (ell - h) - (k + ell - j - h),
                 "both independent binomial powers retain their full sign exponent")

    q_wilson, q_scalar = sp.symbols("Q_lambdaTCWlambda Q_Sigma")
    # The odd derivation of an even power has no alternating product signs.
    # Differentiate a symbolic integer power formally, retaining both contacts.
    positive_k = sp.Symbol("k", integer=True, positive=True)
    reflected_power = (wilson - 16 * scalar)**positive_k
    differentiated = (sp.diff(reflected_power, wilson) * q_wilson
                      + sp.diff(reflected_power, scalar) * q_scalar)
    expected = (positive_k * (wilson - 16 * scalar)**(positive_k - 1)
                * (q_wilson - 16 * q_scalar))
    # The exponent is a positive integer, so combining these powers is a
    # polynomial identity, including at zero; no complex branch is selected.
    require_zero(sp.powdenest(differentiated - expected, force=True),
                 "the complete reflected contact keeps its scalar term")
    return {
        "full_wilson_insertion_reflection": "lambda^T C W lambda - 16 Sigma",
        "scalar_insertion_reflection": "-Sigma",
        "full_even_insertion_reflection_squared": "identity",
        "both_history_binomial_sums": "all j=0,...,k and h=0,...,l, independently",
        "binomial_identity_scope": "general Pascal induction with both endpoint coefficients and base degree zero",
        "full_scalar_and_wilson_contacts_retained": True,
        "physical_pfaffian_coefficients_evaluated": False,
    }


def verify_complete_source_algebra() -> dict:
    # Formal whole scalar amplitudes.  No physical values are assigned.
    e1k, e2k, b1k, b2k, e1l, e2l, b1l, b2l = sp.symbols(
        "ell1_chiE_k ell2_chiE_k ell1_chiB_k ell2_chiB_k "
        "ell1_chiE_l ell2_chiE_l ell1_chiB_l ell2_chiB_l"
    )
    paired_original = ((b1k - e1k) * e2l - (b2k - e2k) * e1l
                       + (b1l - e1l) * e2k - (b2l - e2l) * e1k)
    paired_surviving = e2k * b1l - e1k * b2l + e2l * b1k - e1l * b2k
    require_zero(paired_original - paired_surviving,
                 "all pure electric terms cancel after the complete degree exchange")
    require_zero((e2k * e1l - e1k * e2l) + (e2l * e1k - e1l * e2k),
                 "generic k,l exchange includes both ordered terms")

    # Complete complex numerical source coefficients after Berezin integration.
    # The re/im symbols here are scalar coefficient coordinates, not spinors.
    source_names = [
        "U_ell2_chiE_k", "U_ell1_chiE_k", "U_ell1_chiB_k", "U_ell2_chiB_k",
        "V_ell2_chiE_l", "V_ell1_chiE_l", "V_ell1_chiB_l", "V_ell2_chiB_l",
    ]
    sources = []
    for name in source_names:
        real, imaginary = sp.symbols(name + "_real " + name + "_imaginary", real=True)
        sources.append(real + sp.I * imaginary)
    ue2, ue1, ub1, ub2, ve2, ve1, vb1, vb2 = sources

    four_products = ue2 * vb1 - ue1 * vb2 - ve2 * ub1 + ve1 * ub2

    def square(value):
        return sp.expand(value * sp.conjugate(value))

    eight_squares = (
        square(ue2 - sp.conjugate(vb1))
        + square(ue1 + sp.conjugate(vb2))
        + square(ve2 + sp.conjugate(ub1))
        + square(ve1 - sp.conjugate(ub2))
        - square(ue2 + sp.conjugate(vb1))
        - square(ue1 - sp.conjugate(vb2))
        - square(ve2 - sp.conjugate(ub1))
        - square(ve1 + sp.conjugate(ub2))
    )
    real_four_products = sp.expand((four_products + sp.conjugate(four_products)) / 2)
    require_zero(eight_squares + 4 * real_four_products,
                 "the complete eight-square brace equals minus four times the full real four-product brace")
    require_zero(sp.Rational(1, 8) * eight_squares + sp.Rational(1, 2) * real_four_products,
                 "the ordered-domain coefficient has its original negative orientation")

    exchange = {ue2: ve2, ue1: ve1, ub1: vb1, ub2: vb2,
                ve2: ue2, ve1: ue1, vb1: ub1, vb2: ub2}
    exchanged = four_products.xreplace(exchange)
    require_zero(exchanged + four_products, "full history and degree exchange reverses the complete brace")

    # Axial source transformation: two factors i give -1.  The original
    # C and C gamma0 readouts have gamma5 conjugation signs +1 and -1.
    ordinary_sign = sp.I**2 * 1
    gamma_zero_sign = sp.I**2 * (-1)
    assert ordinary_sign == -1 and gamma_zero_sign == 1
    full_series_signs = {
        "ell1((partial_0^c chi^E)_t chi(0)^T)": int(ordinary_sign),
        "ell2((partial_0^c chi^E)_t chi(0)^T)": int(gamma_zero_sign),
        "ell1((partial_0^c chi^B)_t chi(0)^T)": int(ordinary_sign),
        "ell2((partial_0^c chi^B)_t chi(0)^T)": int(gamma_zero_sign),
    }
    nonconstant_multipliers = [
        gamma_zero_sign * ordinary_sign - 1,
        ordinary_sign * gamma_zero_sign - 1,
        gamma_zero_sign * ordinary_sign - 1,
        ordinary_sign * gamma_zero_sign - 1,
    ]
    assert nonconstant_multipliers == [-2, -2, -2, -2]
    full_domain_coefficient = -sp.Rational(1, 2) * sp.Rational(1, 2)
    ordered_coefficient = 2 * full_domain_coefficient
    square_coefficient = -ordered_coefficient / 4
    original_center_return = full_domain_coefficient * (-2)
    assert full_domain_coefficient == -sp.Rational(1, 4)
    assert ordered_coefficient == -sp.Rational(1, 2)
    assert square_coefficient == sp.Rational(1, 8)
    assert original_center_return == sp.Rational(1, 2)
    return {
        "complete_degree_exchange_identity": True,
        "pointwise_unequal_degree_pure_electric_zero_claimed": False,
        "complex_source_coefficients_retained": 8,
        "complete_signed_products_retained": 4,
        "complete_squared_moduli_retained": 8,
        "eight_square_identity": "square difference = -4 Re(full signed four-product brace)",
        "full_domain_coefficient": str(full_domain_coefficient),
        "ordered_domain_coefficient": str(ordered_coefficient),
        "reversed_square_difference_coefficient": str(square_coefficient),
        "full_series_axial_signs": full_series_signs,
        "all_nonconstant_product_multipliers": [int(value) for value in nonconstant_multipliers],
        "resummed_center_coefficient": str(original_center_return),
        "resummed_center_is_original_unknown": True,
        "physical_signed_value_or_moment_dominance_computed": False,
    }


def make_record() -> dict:
    sources = verify_whole_sources()
    periods = [verify_all_characters(36), verify_all_characters(39)]
    reflected = verify_reflected_insertions()
    algebra = verify_complete_source_algebra()
    cutoff = 36
    assert 12 * cutoff**4 == 20155392
    assert 6 * cutoff**4 - 1 == 10077695
    assert (6 * cutoff**4)**2 - 1 == 101559956668415
    artifact_paths = [
        HERE / "complete_translation_character_defect.md",
        Path(__file__).resolve(),
        PROVENANCE,
        HERE.parent / "moment/complete_paired_insertion_haar_moments.md",
        HERE.parent / "moment/source_provenance.json",
    ]
    return {
        "author": "ChatGPT, GPT-6 Astra Pro, /root/translation_defect",
        "human_operator": "Li Botao",
        "input_commit": INPUT_COMMIT,
        "input_tree": INPUT_TREE,
        "passed": True,
        "new_primary_method_groups": 1,
        "new_diagnostic_method_groups": 0,
        "new_completion_credit": 0,
        "scope": "One joined exact translation/reflection/paired-insertion identity replay; no physical one-sided certificate.",
        "complete_character_checks": periods,
        "full_reflected_insertions": reflected,
        "complete_signed_source_algebra": algebra,
        "first_admitted_cutoff": {
            "N": cutoff,
            "original_majorana_generators": 12 * cutoff**4,
            "full_insertion_upper_degree_each_history": 6 * cutoff**4 - 1,
            "nonconstant_ordered_insertion_degree_pairs": (6 * cutoff**4)**2 - 1,
            "physical_coefficients_materialized": False,
        },
        "sources": sources,
        "artifacts": [binding(path) for path in artifact_paths],
        "same_mass_endpoint_signs_established": False,
        "determinant_margin_established": False,
        "admissible_small_ratio_sequence_established": False,
        "uniform_physical_signal_bound_established": False,
        "direct_ward_changed": False,
        "ledger_changed": False,
        "reviewed": "1011/25",
        "target": "809/20",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    record = make_record()
    if args.write_receipt:
        RECEIPT.write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
        disposition = "wrote frozen receipt"
    else:
        frozen = json.loads(RECEIPT.read_text())
        assert frozen == record, "frozen receipt differs; inspect source or artifact changes"
        disposition = "matched frozen receipt; no files written"
    print(json.dumps({
        "passed": True,
        "disposition": disposition,
        "new_primary_method_groups": 1,
        "new_diagnostic_method_groups": 0,
        "new_completion_credit": 0,
        "physical_sign_certificate": False,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
