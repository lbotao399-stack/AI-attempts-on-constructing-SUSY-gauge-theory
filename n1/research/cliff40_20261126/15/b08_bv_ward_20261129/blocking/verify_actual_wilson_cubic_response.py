#!/usr/bin/env python3
"""Actual full-spinor Wilson cubic/link/source response, exact fixed-field test.

This supplements the eight-chi-row family check.  It uses all five links
incident on the local supersymmetry slice, all three adjoint generators,
all four ghost outputs and all four original chi probe outputs.  It does
not integrate gauge fields or assert a Ward zero on the short period.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
from functools import lru_cache
from pathlib import Path

import sympy as sp
from sympy.polys.domains import QQ_I


HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location(
    "bv36_complete_wilson", HERE.parent / "comparison" / "wilson_fixture.py")
fixture_module = importlib.util.module_from_spec(spec)
assert spec.loader is not None
spec.loader.exec_module(fixture_module)
equal = fixture_module.equal
product = fixture_module.exact_product
pfaffian = fixture_module.pfaffian


@lru_cache(maxsize=None)
def complete_minor_pfaffian(matrix, first, second):
    retained = [index for index in range(matrix.rows) if index not in (first, second)]
    return pfaffian(matrix.extract(retained, retained))


def pfaffian_directional_derivative(matrix, derivative):
    immutable = matrix.as_immutable()
    return sp.cancel(sum((
        (-1)**(first+second+1)*derivative[first, second]
        * complete_minor_pfaffian(immutable, first, second)
        for first in range(matrix.rows) for second in range(first+1, matrix.rows)
        if derivative[first, second] != 0), sp.S.Zero))


def original_link_data(fixture):
    pauli = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    generators = [-sp.I*item/2 for item in pauli]
    fundamental = [(sp.eye(2)-sp.I*item)/sp.sqrt(2) for item in pauli]
    adjoint_generators = [sp.Matrix(3, 3, lambda row, column:
                                    sp.LeviCivita(color, column, row))
                          for color in range(3)]

    def link(time, direction):
        time %= 3
        return (fundamental[0] if time == 2 else sp.eye(2)) if direction == 0 else (
            fundamental[(direction-1+time) % 3])

    def adjoint(time, direction):
        matrix = link(time, direction)
        return sp.Matrix(3, 3, lambda row, column:
                         sp.simplify(-2*sp.trace(generators[row]*matrix
                                                * generators[column]*matrix.H)))

    def source_derivative(edge, color, source_time):
        # Independently differentiate each occurrence in all original leaves.
        result = sp.zeros(4, 36)
        leaves_seen = 0
        occurrences = 0
        for mu in range(4):
            for nu in range(mu+1, 4):
                p, q, n, r = (mu, 1), (nu, 1), (mu, -1), (nu, -1)
                derivative_curvature = sp.zeros(2)
                curvature = sp.zeros(2)
                for leaf in [(p, q, n, r), (q, n, r, p),
                             (n, r, p, q), (r, p, q, n)]:
                    factors, derivative_factors = [], []
                    time = source_time
                    for direction, sign in leaf:
                        if sign == 1:
                            actual_edge = (time % 3, direction)
                            factor = link(*actual_edge)
                            differentiated = generators[color]*factor
                            time += int(direction == 0)
                        else:
                            time -= int(direction == 0)
                            actual_edge = (time % 3, direction)
                            factor = link(*actual_edge).H
                            differentiated = -factor*generators[color]
                        factors.append(factor)
                        derivative_factors.append(differentiated if actual_edge == edge else sp.zeros(2))
                        occurrences += int(actual_edge == edge)
                    assert time == source_time
                    plaquette = sp.eye(2)
                    for factor in factors:
                        plaquette *= factor
                    derivative_plaquette = sp.zeros(2)
                    for position, differentiated in enumerate(derivative_factors):
                        if differentiated == sp.zeros(2):
                            continue
                        term = sp.eye(2)
                        for index, factor in enumerate(factors):
                            term *= differentiated if index == position else factor
                        derivative_plaquette += term
                    curvature += (plaquette-plaquette.H)/8
                    derivative_curvature += (derivative_plaquette-derivative_plaquette.H)/8
                    leaves_seen += 1
                for physical_color in range(3):
                    coefficient = sp.simplify(-2*sp.trace(generators[physical_color]*curvature))
                    equal(coefficient, fixture["curvatures"][source_time, mu, nu][physical_color])
                    derivative_coefficient = sp.simplify(
                        -2*sp.trace(generators[physical_color]*derivative_curvature))
                    clifford = fixture["gamma"][mu]*fixture["gamma"][nu]*derivative_coefficient
                    for spinor in range(4):
                        result[:, 12*source_time+3*spinor+physical_color] += clifford[:, spinor]
        assert leaves_seen == 24
        return result, occurrences

    def wilson_derivative(edge, color):
        time, direction = edge
        next_time = (time+1) % 3 if direction == 0 else time
        change = sp.zeros(36)
        seam = -1 if direction == 0 and time == 2 else 1
        change[12*time:12*(time+1), 12*next_time:12*(next_time+1)] = (
            seam*sp.kronecker_product(sp.eye(4), adjoint_generators[color]*adjoint(*edge)))
        spin = sp.kronecker_product(sp.eye(3), fixture["gamma"][direction], sp.eye(3))
        derivative = -((sp.eye(36)-spin)*change+(sp.eye(36)+spin)*change.H)/2
        skew_derivative = fixture["full_charge"]*derivative
        equal(skew_derivative.T, -skew_derivative)
        return skew_derivative

    def variation_row(edge, color):
        # Coefficient of the complete local commuting xi(1) in v_e^a/g.
        time, direction = edge
        next_time = (time+1) % 3 if direction == 0 else time
        row, row_derivative = sp.zeros(4, 36), sp.zeros(4, 36)
        spin = fixture["charge"]*fixture["gamma"][direction]
        transported = adjoint(*edge)
        differentiated = adjoint_generators[color]*transported
        for physical_color in range(3):
            for spinor in range(4):
                if time == 1 and physical_color == color:
                    row[:, 12*time+3*spinor+physical_color] += spin[spinor, :].T/2
                if next_time == 1:
                    row[:, 12*next_time+3*spinor+physical_color] += (
                        transported[color, physical_color]*spin[spinor, :].T/2)
                    row_derivative[:, 12*next_time+3*spinor+physical_color] += (
                        differentiated[color, physical_color]*spin[spinor, :].T/2)
        # This vanishes because (ad T_a)^{a b}=0, not by omitting it.
        equal(row_derivative, sp.zeros(4, 36))
        return row, row_derivative

    def gauge_force(edge, color):
        force = sp.S.Zero
        occurrence_count = 0
        for base_time in range(3):
            for mu in range(4):
                for nu in range(mu+1, 4):
                    factors, derivatives = [], []
                    time = base_time
                    for direction, sign in [(mu, 1), (nu, 1), (mu, -1), (nu, -1)]:
                        if sign == 1:
                            actual_edge = (time % 3, direction)
                            factor = link(*actual_edge)
                            changed = generators[color]*factor
                            time += int(direction == 0)
                        else:
                            time -= int(direction == 0)
                            actual_edge = (time % 3, direction)
                            factor = link(*actual_edge).H
                            changed = -factor*generators[color]
                        factors.append(factor)
                        derivatives.append(changed if actual_edge == edge else sp.zeros(2))
                        occurrence_count += int(actual_edge == edge)
                    assert time == base_time
                    for position, changed in enumerate(derivatives):
                        if changed == sp.zeros(2):
                            continue
                        term = sp.eye(2)
                        for index, factor in enumerate(factors):
                            term *= changed if index == position else factor
                        # Original S_W = 2 sum_p (2 - tr U_p).
                        force -= 2*sp.trace(term)
        force = sp.simplify(force)
        assert force.is_Rational
        return force, occurrence_count

    return source_derivative, wilson_derivative, variation_row, gauge_force


def run():
    fixture = fixture_module.build_fixture()
    matrix = fixture["skew"]
    covariance = matrix.to_DM().convert_to(QQ_I).inv().to_Matrix()
    vacuum = pfaffian(matrix)
    original_charge = pfaffian(fixture["full_charge"])
    probe = fixture["chi"][0]
    solved_probe = product(covariance, probe.T)
    source_derivative, wilson_derivative, variation_row, gauge_force = original_link_data(fixture)
    active_links = [(1, 1), (1, 2), (1, 3), (0, 0), (1, 0)]
    cubic_total = sp.zeros(4)
    contact_total = sp.zeros(4)
    response_total = sp.zeros(4)
    gauge_force_total = sp.zeros(4)
    union_pairs = set()
    terms = 0
    all_rows = []
    differentiated_probe_rows = []
    records = []
    for edge in active_links:
        for color in range(3):
            derivative = wilson_derivative(edge, color)
            row, row_derivative = variation_row(edge, color)
            probe_derivative, occurrences = source_derivative(edge, color, 0)
            differentiated_probe_rows.append(probe_derivative)
            force, force_occurrences = gauge_force(edge, color)
            row_covariance = product(row, covariance)
            pair = product(row_covariance, probe.T)
            trace = sp.trace(product(covariance, derivative))
            direct_four = sp.zeros(4)
            pairs = [(first, second) for first in range(36) for second in range(first+1, 36)
                     if derivative[first, second] != 0]
            union_pairs.update(pairs)
            # Complete ordered four-fermion Wick contraction, summing every
            # nonzero physical matrix pair and all 16 output pairs.
            for first, second in pairs:
                direct_four += derivative[first, second]*(
                    row_covariance[:, first]*solved_probe[second, :]
                    - row_covariance[:, second]*solved_probe[first, :]
                    + covariance[first, second]*pair)
            collapsed_four = product(row_covariance, derivative, solved_probe)-trace*pair/2
            equal(direct_four, collapsed_four)
            all_rows.append(row)
            terms += len(pairs)*16*3
            # Exact derivative of the complete original vacuum Pfaffian.
            direct_vacuum_derivative = pfaffian_directional_derivative(matrix, derivative)
            equal(direct_vacuum_derivative, vacuum*trace/2)
            row_contact = product(row_derivative, covariance, probe.T)
            probe_contact = product(row_covariance, probe_derivative.T)
            direct_response = row_contact+probe_contact-direct_four
            response_from_reused_density = (
                row_contact+probe_contact-product(row_covariance, derivative, solved_probe)+trace*pair/2)
            equal(direct_response, response_from_reused_density)
            # Independent derivative of one complete bordered Pfaffian for
            # each actual link/color, with its row contacts differentiated.
            columns = row[0, :].T.row_join(probe[0, :].T)
            columns_derivative = row_derivative[0, :].T.row_join(probe_derivative[0, :].T)
            bordered = matrix.row_join(columns).col_join((-columns.T).row_join(sp.zeros(2)))
            bordered_derivative = derivative.row_join(columns_derivative).col_join(
                (-columns_derivative.T).row_join(sp.zeros(2)))
            raw_derivative = pfaffian_directional_derivative(bordered, bordered_derivative)
            equal(raw_derivative, vacuum*direct_response[0, 0])
            cubic_total += direct_four
            contact_total += row_contact+probe_contact
            response_total += direct_response
            gauge_force_total += force*pair
            records.append({"link": list(edge), "adjoint_generator": color+1,
                            "physical_upper_matrix_pairs": len(pairs),
                            "all_spinor_output_pairs": 16,
                            "original_probe_link_occurrences": occurrences,
                            "original_plaquette_link_occurrences": force_occurrences,
                            "original_gauge_force": str(force),
                            "source_derivative_nonzero": probe_derivative != sp.zeros(4, 36),
                            "original_variation_row_derivative_checked_zero": True,
                            "direct_vacuum_pfaffian_derivative_checked": True,
                            "independent_bordered_pfaffian_derivative_checked": True})
    assert cubic_total != sp.zeros(4)
    assert contact_total != sp.zeros(4)
    equal(response_total, contact_total-cubic_total)
    # Original Q_xi lambda = shift * xi/g, with every color/spinor row.
    fermion_shift = sp.zeros(36, 4)
    for physical_color in range(3):
        curvature_clifford = sum((fixture["gamma"][mu]*fixture["gamma"][nu]
                                  * fixture["curvatures"][1, mu, nu][physical_color]
                                  for mu in range(4) for nu in range(mu+1, 4)), sp.zeros(4))
        for spinor in range(4):
            fermion_shift[12+3*spinor+physical_color, :] = -curvature_clifford[spinor, :]
    complete_linear_fermion_response = product(fermion_shift.T, matrix, covariance, probe.T)
    equal(complete_linear_fermion_response, fermion_shift.T*probe.T)
    equal(complete_linear_fermion_response, sp.zeros(4))
    # Compare the actual first ghost/probe BV coefficient with the complete
    # source-inclusive gauge divergence at the prescribed formula g^2=1/log 3.
    # This period-three fixed-field fixture is not an admissible N^4 family.
    coupling = 1/sp.sqrt(sp.log(3))
    bv_coefficient = (gauge_force_total+complete_linear_fermion_response)/coupling \
                     + coupling*(cubic_total-contact_total)
    gauge_divergence = coupling*response_total-gauge_force_total/coupling
    equal(bv_coefficient, -gauge_divergence)
    assert gauge_force_total != sp.zeros(4)
    # A rational enclosure, using 1 < log(3) < 2, proves a complete
    # matrix coefficient is nonzero. This is not an integrated endpoint.
    nonzero_witness = None
    for ghost_output in range(4):
        for probe_output in range(4):
            for part_name, part in [("real", sp.re), ("imaginary", sp.im)]:
                force_entry = sp.cancel(part(gauge_force_total[ghost_output, probe_output]))
                rest_entry = sp.cancel(part((cubic_total-contact_total)[ghost_output, probe_output]))
                assert force_entry.is_Rational and rest_entry.is_Rational
                lower = min(force_entry+rest_entry, 2*force_entry+rest_entry)
                upper = max(force_entry+rest_entry, 2*force_entry+rest_entry)
                if lower > 0 or upper < 0:
                    nonzero_witness = {"ghost_output": ghost_output+1,
                                       "probe_output": probe_output+1,
                                       "part": part_name,
                                       "coefficient": "full fixed-field BV coefficient divided by g",
                                       "rational_lower": str(lower),
                                       "rational_upper": str(upper),
                                       "log_3_enclosure": ["1", "2"]}
                    break
            if nonzero_witness is not None:
                break
        if nonzero_witness is not None:
            break
    assert nonzero_witness is not None
    total_span = sp.Matrix.vstack(*all_rows)
    assert total_span.rank() == 12
    # The four original probe outputs are independent of those slice-one rows.
    assert sp.Matrix.vstack(total_span, probe).rank() == 16
    differentiated_probe_span = sp.Matrix.vstack(*differentiated_probe_rows)
    differentiated_probe_rank = differentiated_probe_span.rank()
    complete_row_rank = sp.Matrix.vstack(total_span, probe, differentiated_probe_span).rank()
    assert differentiated_probe_rank == 12
    assert complete_row_rank == 24
    assert any(record["source_derivative_nonzero"] for record in records)
    return {
        "status": "passed", "scientific_groups": 1,
        "input_commit": "cf04f3e55e27f4948e592b68417876e33a29ad59",
        "scope": "Complete fixed-field Wilson cubic/link/source response on 3 x 1 x 1 x 1; no integrated Ward zero or tuning.",
        "majorana_coordinates": 36, "mass": str(fixture["mass"]),
        "temporal_condition": "antiperiodic", "local_ghost_time": 1,
        "original_probe_time": 0, "full_ghost_spinor_outputs": 4,
        "full_probe_spinor_outputs": 4,
        "active_original_links": 5, "link_color_derivatives": len(records),
        "actual_variation_rows": 60, "variation_row_span_rank": 12,
        "variation_plus_original_probe_span_rank": 16,
        "differentiated_probe_rows": 60,
        "differentiated_probe_span_rank": differentiated_probe_rank,
        "variation_original_and_differentiated_probe_span_rank": complete_row_rank,
        "union_original_matrix_pairs": len(union_pairs),
        "nonzero_original_matrix_pair_occurrences": sum(record["physical_upper_matrix_pairs"] for record in records),
        "generated_four_field_wick_summands_before_zero_simplification": terms,
        "shared_full_covariance_matrices": 1,
        "shared_complete_vacuum_pfaffians": 1,
        "independent_complete_vacuum_pfaffian_derivatives": 15,
        "independent_bordered_pfaffian_derivatives": 15,
        "independent_minor_pfaffians_after_cache": complete_minor_pfaffian.cache_info().currsize,
        "four_field_spinor_matrix_equalities": 15,
        "raw_response_spinor_matrix_equalities": 15,
        "records": records,
        "sum_four_field_coefficient": [[str(sp.cancel(value)) for value in row]
                                        for row in cubic_total.tolist()],
        "sum_source_contact_coefficient": [[str(sp.cancel(value)) for value in row]
                                           for row in contact_total.tolist()],
        "sum_original_gauge_force_coefficient": [[str(sp.cancel(value)) for value in row]
                                                  for row in gauge_force_total.tolist()],
        "normalized_vacuum_pfaffian": str(sp.cancel(vacuum/original_charge)),
        "cubic_and_source_contact_both_nonzero": True,
        "gauge_force_term_deleted": False,
        "gauge_force_term_evaluated_in_this_subcheck": True,
        "all_original_positive_plaquettes_differentiated": 18,
        "complete_linear_fermion_response_zero_by_original_support": True,
        "complete_BV_coefficient_equals_negative_gauge_divergence": True,
        "complete_fixed_field_BV_coefficient_nonzero": True,
        "fixed_field_nonzero_witness": nonzero_witness,
        "fixture_coupling_formula": "g^2=1/log(3), beta=4 log(3)",
        "original_N36_gauge_integral_evaluated": False,
        "trajectory_bound_or_tuned_family": False,
        "new_completion_credit": "0",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    receipt = run()
    path = HERE / "actual_wilson_cubic_response_certificate.json"
    if args.write:
        path.write_text(json.dumps(receipt, indent=2, sort_keys=True)+"\n")
    else:
        assert receipt == json.loads(path.read_text())
    print(json.dumps(receipt, indent=2, sort_keys=True))
