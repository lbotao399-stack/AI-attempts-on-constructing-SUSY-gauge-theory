#!/usr/bin/env python3
"""Exact verification and frozen receipt for the complete local source tensor."""

import argparse
from collections import Counter
from functools import lru_cache
import hashlib
from itertools import combinations
import json
from pathlib import Path
import sys

import sympy as sp
from sympy.polys.domains import QQ_I

# Isolated Python omits the script directory from sys.path.  Resolve only
# this verifier's sibling module, independently of the working directory.
sys.path.insert(0, str(Path(__file__).resolve().parent))
import structured_haar as sh


HERE = Path(__file__).resolve().parent
ASSERTIONS = 0


def require(condition):
    global ASSERTIONS
    ASSERTIONS += 1
    assert bool(condition)


def exact(value):
    return str(sp.factor(value))


def evaluate(polynomial_value, point):
    return sum((coefficient * sp.prod(value ** exponent for value, exponent in zip(point, powers))
                for powers, coefficient in polynomial_value.items()), QQ_I.zero)


def wedge_sign(first, second):
    if first & second:
        return 0
    crossings = sum((second & ((1 << index) - 1)).bit_count()
                    for index in range(first.bit_length()) if first & (1 << index))
    return (-1) ** crossings


def grassmann_product(first, second):
    answer = {}
    for first_mask, first_value in first.items():
        for second_mask, second_value in second.items():
            sign = wedge_sign(first_mask, second_mask)
            if sign:
                key = first_mask | second_mask
                answer[key] = answer.get(key, QQ_I.zero) + sign * first_value * second_value
    return {mask: value for mask, value in answer.items() if value}


def grassmann_gaussian(entries):
    answer = {0: QQ_I.one}
    for first in range(12):
        for second in range(first + 1, 12):
            if entries[first][second]:
                answer = grassmann_product(answer, {
                    0: QQ_I.one,
                    (1 << first) | (1 << second): -entries[first][second]})
    return answer


def inserted_gaussian(gaussian, entries):
    insertion = {(1 << first) | (1 << second): -entries[first][second]
                 for first in range(12) for second in range(first + 1, 12)
                 if entries[first][second]}
    return grassmann_product(gaussian, insertion)


def source_from_gaussian(gaussian, indices):
    source_mask = sum(1 << index for index in indices)
    complement = ((1 << 12) - 1) ^ source_mask
    # Pf(C_f)=-1, and (-1)^(12/2)=1 for the Gaussian orientation.
    return -wedge_sign(complement, source_mask) * gaussian.get(complement, QQ_I.zero)


def numeric_pfaffian(entries):
    @lru_cache(None)
    def value(indices):
        if not indices:
            return QQ_I.one
        return sum(((-1) ** (position + 1) * entries[indices[0]][indices[position]]
                    * value(indices[1:position] + indices[position + 1:])
                    for position in range(1, len(indices))
                    if entries[indices[0]][indices[position]]), QQ_I.zero)
    return value(tuple(range(len(entries))))


@lru_cache(None)
def recurrence_moment(powers):
    if any(power % 2 for power in powers):
        return sp.S.Zero
    if not any(powers):
        return sp.S.One
    index = next(index for index, power in enumerate(powers) if power)
    smaller = list(powers)
    smaller[index] -= 2
    return sp.Rational(powers[index] - 1, sum(powers) + 2) * recurrence_moment(tuple(smaller))


def signed_totals(first, second):
    positive, negative = sp.S.Zero, sp.S.Zero
    for powers, coefficient in (first * sh.conjugate(second)).items():
        value = QQ_I.to_sympy(coefficient) * sh.haar_monomial(powers)
        require(sp.im(value) == 0)
        if value > 0:
            positive += value
        elif value < 0:
            negative -= value
    return {"positive_contribution": exact(positive),
            "negative_magnitude": exact(negative),
            "signed_sum": exact(positive - negative),
            "absolute_coefficient_sum": exact(positive + negative)}


def contraction_counts(labels, basis, coefficients, moments, pairs):
    left = sp.zeros(coefficients.rows, moments.cols)
    left_products = 0
    for row in range(coefficients.rows):
        for middle in range(coefficients.cols):
            if coefficients[row, middle] != 0:
                for column in range(moments.cols):
                    if moments[middle, column] != 0:
                        left[row, column] += coefficients[row, middle] * moments[middle, column]
                        left_products += 1
    final_products, fresh_products = 0, 0
    values = {}
    indices = {label: index for index, label in enumerate(labels)}
    for first, second in pairs:
        first_row, second_row = indices[first], indices[second]
        value = sp.S.Zero
        for middle in range(coefficients.cols):
            if left[first_row, middle] != 0 and coefficients[second_row, middle] != 0:
                value += left[first_row, middle] * sp.conjugate(coefficients[second_row, middle])
                final_products += 1
        for first_column in range(coefficients.cols):
            if coefficients[first_row, first_column] != 0:
                for second_column in range(coefficients.cols):
                    if coefficients[second_row, second_column] != 0 and moments[first_column, second_column] != 0:
                        fresh_products += 1
        values[(first, second)] = value
    nonzero_powers = {tuple(first + second for first, second in zip(a, b))
                      for a in basis for b in basis
                      if sh.haar_monomial(tuple(first + second for first, second in zip(a, b))) != 0}
    return {"output_pair_count": len(pairs),
            "shared_basis_size": len(basis),
            "nonzero_moment_matrix_entries": sum(bool(value != 0) for value in moments),
            "distinct_nonzero_monomial_moments": len(nonzero_powers),
            "coefficient_nonzeros": sum(bool(value != 0) for value in coefficients),
            "shared_first_matrix_product_terms": left_products,
            "requested_second_matrix_product_terms": final_products,
            "total_shared_contraction_product_terms": left_products + final_products,
            "fresh_requested_pair_nonzero_moment_terms": fresh_products,
            "rational_roundoff_error": "0",
            "excludes_polynomial_formation_and_integer_bit_cost": True}, values


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    arguments = parser.parse_args()
    data = sh.fixture_data()
    gamma, charge = data["gamma"], data["charge"]
    for first in range(4):
        for second in range(4):
            require(gamma[first] * gamma[second] + gamma[second] * gamma[first]
                    == (2 * sp.eye(4) if first == second else sp.zeros(4)))
        require(gamma[first].T * data["spin_charge"] == -data["spin_charge"] * gamma[first])
    require(data["fixed_second"] * data["fixed_third"] != data["fixed_third"] * data["fixed_second"])
    require((data["skew"] + data["skew"].T).applyfunc(sp.expand) == sp.zeros(12))
    for entry in (data["rotation"].T * data["rotation"] - sp.eye(3)):
        require(sh.polynomial(entry) == 0)

    complete = sh.complete_source_polynomial()
    mass_complete = sh.complete_source_polynomial(True)
    require(len(complete) == 2048 and len(mass_complete) == 2048)
    require(Counter(map(len, complete)) == {0: 1, 2: 66, 4: 495, 6: 924, 8: 495, 10: 66, 12: 1})
    require(data["counts"] == {"pfaffian_multiplications": 6307, "mass_jet_product_terms": 7315})
    point = [QQ_I.from_sympy(sp.Rational(value, 5)) for value in (1, 2, 2, 4)]
    require(sum(value * value for value in point) == QQ_I.one)
    entries = [[evaluate(value, point) for value in row] for row in data["entries"]]
    mass_entries = [[QQ_I.from_sympy(charge[i, j]) for j in range(12)] for i in range(12)]
    require(numeric_pfaffian(mass_entries) == -QQ_I.one)
    gauge_entries = [[evaluate(sh.differentiate_link(value), point) for value in row]
                     for row in data["entries"]]
    gaussian = grassmann_gaussian(entries)
    mass_gaussian = inserted_gaussian(gaussian, mass_entries)
    gauge_gaussian = inserted_gaussian(gaussian, gauge_entries)
    gauge_source_nonzero = 0
    for indices, value in complete.items():
        require(evaluate(value, point) == source_from_gaussian(gaussian, indices))
        require(evaluate(mass_complete[indices], point) == source_from_gaussian(mass_gaussian, indices))
        link_jet = sh.differentiate_link(value)
        require(evaluate(link_jet, point) == source_from_gaussian(gauge_gaussian, indices))
        gauge_source_nonzero += bool(link_jet)
        for direction in range(3):
            require(sh.haar(sh.differentiate_link(value, direction)) == 0)
    require(gauge_source_nonzero > 0)

    # Complete tensor: no source row has yet been chosen.
    open_sources = sh.open_two_source_tensor()
    labels, basis, coefficients, moments, gram = sh.pair_table_from_shared_moments(open_sources)
    require(len(labels) == 66 and len(basis) == 35)
    require(sum(bool(value != 0) for value in moments) == 197)
    lower, diagonal = moments.LDLdecomposition(hermitian=True)
    require(lower * diagonal * lower.T == moments)
    require(all(value > 0 for value in diagonal.diagonal()))
    require(coefficients.rank() == 19)
    require(gram.H == gram)
    for first, second in combinations(range(66), 2):
        require(gram[first, second] == sh.haar_pair(open_sources[labels[first]], open_sources[labels[second]]))
    for index in range(66):
        require(gram[index, index] == sh.haar_pair(open_sources[labels[index]], open_sources[labels[index]]))
        require(gram[index, index] >= 0)
    negative_off_diagonals = sum(bool(sp.re(gram[i, j]) < 0) for i in range(66) for j in range(i + 1, 66))
    require(negative_off_diagonals == 450)
    pairs = [(labels[i], labels[j]) for i in range(66) for j in range(i, 66)]
    open_counts, open_reused = contraction_counts(labels, basis, coefficients, moments, pairs)
    for (first, second), value in open_reused.items():
        require(value == gram[labels.index(first), labels.index(second)])

    # Auxiliary clover-form rows: every one of the 48 spinor entries remains.
    polynomials = sh.fixture_polynomials()
    scalar_labels, scalar_basis, scalar_coefficients, scalar_moments, scalar_gram = sh.pair_table_from_shared_moments(polynomials)
    require(len(scalar_basis) == 84)
    require(all(sh.conjugate(value) == value for value in polynomials.values()))
    for row in sh.auxiliary_correlations().values():
        require(len(row) == 4 and all(len(items) == 4 for items in row))
    used_moments = {tuple(a + b for a, b in zip(first, second))
                    for first in scalar_basis for second in scalar_basis}
    for powers in used_moments:
        require(sh.haar_monomial(powers) == recurrence_moment(powers))
    for first in scalar_labels:
        for second in scalar_labels:
            require(scalar_gram[scalar_labels.index(first), scalar_labels.index(second)]
                    == sh.haar_pair(polynomials[first], polynomials[second]))
    scalar_counts, scalar_reused = contraction_counts(scalar_labels, scalar_basis, scalar_coefficients,
                                                     scalar_moments, list(sh.THIRTEEN_PAIRS))
    for pair, value in scalar_reused.items():
        require(value == sh.haar_pair(polynomials[pair[0]], polynomials[pair[1]]))
    all_scalar_pairs = [(scalar_labels[i], scalar_labels[j]) for i in range(6) for j in range(i, 6)]
    full_scalar_counts, _ = contraction_counts(scalar_labels, scalar_basis, scalar_coefficients,
                                              scalar_moments, all_scalar_pairs)
    means = {name: sh.haar(value) for name, value in polynomials.items()}
    require(list(means.values()) == [sp.Rational(2020, 3), sp.Rational(8609, 3), sp.Rational(305, 6),
                                    -sp.Rational(11417, 6), -sp.Rational(1193, 12), sp.Rational(4357, 4)])
    numerator = means["fixture_s2"] * means["fixture_tau1"] - means["fixture_s1"] * means["fixture_tau2"]
    determinant = means["fixture_c1"] * means["fixture_tau2"] - means["fixture_c2"] * means["fixture_tau1"]
    require(numerator == sp.Rational(4816913, 36))
    require(determinant == sp.Rational(36673957, 36))
    same_link_numerator = sh.haar(polynomials["fixture_s2"] * polynomials["fixture_tau1"]
                                  - polynomials["fixture_s1"] * polynomials["fixture_tau2"])
    same_link_determinant = sh.haar(polynomials["fixture_c1"] * polynomials["fixture_tau2"]
                                    - polynomials["fixture_c2"] * polynomials["fixture_tau1"])
    require(numerator != same_link_numerator and determinant != same_link_determinant)

    probe, sinks = sh.auxiliary_source_rows()
    probe_jet = probe.applyfunc(lambda value: sh.differentiate_link(sh.polynomial(value)).as_expr())
    source_jets = {indices: sh.differentiate_link(value) for indices, value in open_sources.items()}
    action_nonzero, row_contact_nonzero = 0, 0
    mass_correlations = {}
    for family, sink in sinks.items():
        sink_jet = sink.applyfunc(lambda value: sh.differentiate_link(sh.polynomial(value)).as_expr())
        action_term = sh.contract_two_source_rows(sink, probe, source_jets)
        sink_term = sh.contract_two_source_rows(sink_jet, probe)
        probe_term = sh.contract_two_source_rows(sink, probe_jet)
        original = sh.auxiliary_correlations()[family]
        mass_correlations[family] = sh.contract_two_source_rows(sink, probe, {
            indices: mass_complete[indices] for indices in open_sources})
        for first in range(4):
            for second in range(4):
                total = sh.sphere(action_term[first][second] + sink_term[first][second] + probe_term[first][second])
                require(total == sh.differentiate_link(original[first][second]))
                require(sh.haar(total) == 0)
                action_nonzero += bool(action_term[first][second])
                row_contact_nonzero += bool(sh.sphere(sink_term[first][second] + probe_term[first][second]))
    require(action_nonzero > 0 and row_contact_nonzero > 0)
    mass_readouts = sh.scalar_readouts(mass_correlations)
    mass_means = {name: sh.haar(value) for name, value in mass_readouts.items()}
    numerator_mass = (mass_means["fixture_s2"] * means["fixture_tau1"]
                      + means["fixture_s2"] * mass_means["fixture_tau1"]
                      - mass_means["fixture_s1"] * means["fixture_tau2"]
                      - means["fixture_s1"] * mass_means["fixture_tau2"])
    determinant_mass = (mass_means["fixture_c1"] * means["fixture_tau2"]
                        + means["fixture_c1"] * mass_means["fixture_tau2"]
                        - mass_means["fixture_c2"] * means["fixture_tau1"]
                        - means["fixture_c2"] * mass_means["fixture_tau1"])
    normalized_numerator_mass = (numerator_mass / means["fixture_c2"] ** 2
                                - 2 * numerator * mass_means["fixture_c2"] / means["fixture_c2"] ** 3)
    normalized_determinant_mass = (determinant_mass / means["fixture_c2"] ** 2
                                  - 2 * determinant * mass_means["fixture_c2"] / means["fixture_c2"] ** 3)
    require(mass_means["fixture_c2"] != 0)
    require(normalized_numerator_mass != numerator_mass / means["fixture_c2"] ** 2)
    require(normalized_determinant_mass != determinant_mass / means["fixture_c2"] ** 2)

    # A decoupled retained zero pair: vacuum Pfaffian zero but its saturated
    # two-source coefficient is minus the normalized fine Pfaffian.
    normalized_fine_pfaffian = complete[()]
    retained_zero_pair_source = -normalized_fine_pfaffian
    require(sh.haar(retained_zero_pair_source) != 0)
    retained_zero = [[QQ_I.zero for _ in range(14)] for _ in range(14)]
    for i in range(12):
        for j in range(12):
            retained_zero[i][j] = entries[i][j]
    require(numeric_pfaffian(retained_zero) == QQ_I.zero)
    bordered_retained_zero = [row + [QQ_I.zero, QQ_I.zero] for row in retained_zero]
    bordered_retained_zero.extend([[QQ_I.zero for _ in range(16)] for _ in range(2)])
    for index in range(2):
        bordered_retained_zero[12 + index][14 + index] = QQ_I.one
        bordered_retained_zero[14 + index][12 + index] = -QQ_I.one
    require(-numeric_pfaffian(bordered_retained_zero) == evaluate(retained_zero_pair_source, point))
    require(gaussian.get((1 << 12) - 1, QQ_I.zero) == evaluate(retained_zero_pair_source, point))

    cancellations = {first + "__" + second: signed_totals(polynomials[first], polynomials[second])
                     for first, second in (("fixture_s2", "fixture_s1"),
                                           ("fixture_s2", "fixture_c1"),
                                           ("fixture_tau1", "fixture_tau2"))}
    source_degree_counts = {str(number): sum(len(indices) == number for indices in complete)
                            for number in range(0, 13, 2)}
    tensor_payload = {
        "source_lists": [list(label) for label in labels],
        "quaternion_basis": [list(powers) for powers in basis],
        "source_coefficients": [[exact(value) for value in coefficients.row(index)] for index in range(66)],
        "haar_moment_matrix": [[exact(value) for value in moments.row(index)] for index in range(35)],
        "complete_hermitian_haar_tensor": [[exact(value) for value in gram.row(index)] for index in range(66)]}
    source_payload = {
        "all_even_source_coefficients": [{"ordered_source_list": list(indices),
                                           "polynomial": sh.encode_polynomial(value),
                                           "mass_derivative": sh.encode_polynomial(mass_complete[indices])}
                                          for indices, value in complete.items()],
        "auxiliary_scalar_readouts": {name: sh.encode_polynomial(value) for name, value in polynomials.items()}}
    tensor_text = json.dumps(tensor_payload, sort_keys=True, indent=2) + "\n"
    source_text = json.dumps(source_payload, sort_keys=True, separators=(",", ":")) + "\n"
    receipt = {
        "input_pr": 228, "input_head": "0325a3c896573496f97788d120467392999c42d0",
        "input_tree": "7316761eaf74b0723634029ecf7c207e1050cf95",
        "method_scope": "one integrated Haar link, two fixed noncommuting spatial links, complete 12-coordinate fine block; auxiliary clover boundary rows",
        "physical_original_separated_current_center_evaluated": False,
        "physical_original_thirteen_haar_bilinears_evaluated": False,
        "physical_trajectory_certificate": False,
        "ledger_modified": False,
        "exact_group_count": 5,
        "exact_group_names": ["complete_wilson_source_and_jet_polynomial",
                              "full_open_source_haar_tensor",
                              "auxiliary_all_spinor_bilinears",
                              "full_link_mass_and_normalization_contacts",
                              "singular_retained_pair"],
        "exact_assertions": ASSERTIONS,
        "complete_source_degree_counts": source_degree_counts,
        "complete_source_mass_jet_count": len(mass_complete),
        "nonzero_complete_source_link_jets": gauge_source_nonzero,
        "pfaffian_reuse_counts": data["counts"],
        "open_two_source_tensor": {"shape": [66, 66], "rank": 19,
                                    "negative_real_upper_triangle_entries": negative_off_diagonals,
                                    "moment_ldl_diagonal": [exact(value) for value in diagonal.diagonal()],
                                    "contraction_counts": open_counts},
        "auxiliary_scalar_order": list(scalar_labels),
        "auxiliary_means": {name: exact(value) for name, value in means.items()},
        "auxiliary_full_six_by_six_haar_table": [[exact(value) for value in scalar_gram.row(index)] for index in range(6)],
        "auxiliary_thirteen_pair_counts": scalar_counts,
        "auxiliary_twenty_one_pair_counts": full_scalar_counts,
        "signed_cancellations": cancellations,
        "auxiliary_independent_history_products": {"numerator_pattern": exact(numerator),
                                                     "determinant_pattern": exact(determinant),
                                                     "ratio": exact(numerator / determinant)},
        "same_link_products_for_contrast": {"numerator_pattern": exact(same_link_numerator),
                                             "determinant_pattern": exact(same_link_determinant)},
        "complete_source_contacts": {"spinor_entries": 48,
                                      "nonzero_action_link_derivatives": action_nonzero,
                                      "nonzero_source_row_link_contacts": row_contact_nonzero,
                                      "all_three_link_derivative_haar_sums_zero": True,
                                      "mass_means": {name: exact(value) for name, value in mass_means.items()},
                                      "normalized_numerator_mass_derivative": exact(normalized_numerator_mass),
                                      "normalized_determinant_mass_derivative": exact(normalized_determinant_mass)},
        "singular_retained_pair": {"vacuum_pfaffian": "0",
                                    "integrated_saturated_source": exact(sh.haar(retained_zero_pair_source)),
                                    "normalized_fine_pfaffian_haar_mean": exact(sh.haar(normalized_fine_pfaffian))},
        "payload_sha256": {"complete_two_source_haar_tensor.json": hashlib.sha256(tensor_text.encode()).hexdigest(),
                           "complete_source_polynomials.json": hashlib.sha256(source_text.encode()).hexdigest()},
        "implementation_sha256": hashlib.sha256((HERE / "structured_haar.py").read_bytes()).hexdigest()}
    files = {"complete_two_source_haar_tensor.json": tensor_text,
             "complete_source_polynomials.json": source_text,
             "structured_haar_certificate.json": json.dumps(receipt, sort_keys=True, indent=2) + "\n"}
    if arguments.write:
        for name, contents in files.items():
            (HERE / name).write_text(contents)
    else:
        for name, contents in files.items():
            require((HERE / name).read_text() == contents)
    print(json.dumps({"status": "passed", "groups": 5, "assertions": receipt["exact_assertions"],
                      "open_source_shape": [66, 66], "all_source_coefficients": 2048,
                      "physical_trajectory_certificate": False}, sort_keys=True))


if __name__ == "__main__":
    main()
