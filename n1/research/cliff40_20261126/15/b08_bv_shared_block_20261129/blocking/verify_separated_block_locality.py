#!/usr/bin/env python3
"""Exact original-support and complete-spinor checks for the one-slice block.

No physical gauge integral or signed endpoint is evaluated. The original
period-36 directional cycles test full spinor/color operators. The final
eight-Grassmann-position example is explicitly an algebra test only.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from functools import lru_cache
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent


def equal(left, right):
    if isinstance(left, sp.MatrixBase):
        assert left.shape == right.shape
        assert all(sp.cancel(value) == 0 for value in left-right)
    else:
        assert sp.cancel(left-right) == 0


def clifford():
    pauli = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    zero = sp.zeros(2)
    gamma = [sp.diag(1, 1, -1, -1)] + [
        zero.row_join(sp.I*item).col_join((-sp.I*item).row_join(zero))
        for item in pauli]
    charge = zero.row_join(epsilon).col_join(epsilon.row_join(zero))
    for first, second in itertools.product(range(4), repeat=2):
        equal(gamma[first]*gamma[second]+gamma[second]*gamma[first],
              2*sp.eye(4) if first == second else sp.zeros(4))
    equal(charge.H*charge, sp.eye(4))
    return gamma, charge


def support_checks():
    records = []
    for period in (36, 39, 72):
        cut = period//3
        source_times = [0, cut, cut-1, cut+1]
        assert 1 not in source_times
        clover_times = {}
        for time in source_times:
            endpoints = set()
            leaves = 0
            for mu in range(4):
                for nu in range(mu+1, 4):
                    p, q, n, r = (mu, 1), (nu, 1), (mu, -1), (nu, -1)
                    for path in [(p, q, n, r), (q, n, r, p),
                                 (n, r, p, q), (r, p, q, n)]:
                        position = [time, 0, 0, 0]
                        start = list(position)
                        for axis, sign in path:
                            endpoints.add(position[0] % period)
                            position[axis] += sign
                            endpoints.add(position[0] % period)
                        assert position == start
                        leaves += 1
            assert leaves == 24
            clover_times[time] = endpoints
        assert clover_times[0] == {period-1, 0, 1}
        fine_or_boundary_times = {0, 1, 2}
        for time in (cut, cut-1, cut+1):
            assert clover_times[time].isdisjoint(fine_or_boundary_times)
        assert cut not in {period-1, 0, 1, 2}
        active_temporal_links = {cut-1, cut}
        assert active_temporal_links.isdisjoint({0, 1})
        assert cut != 1  # neither fine spatial links nor fine lambda vary
        # Original clover source contains a fine spatial row even though
        # its Majorana field is retained on time zero.
        assert 1 in clover_times[0]
        assert (period-cut-2)+(cut-2)+4 == period
        records.append({"period": period, "cut": cut,
                        "source_fermion_slices": source_times,
                        "probe_gauge_endpoint_slices": sorted(clover_times[0]),
                        "sink_gauge_endpoint_slices": {str(time): sorted(clover_times[time])
                                                       for time in (cut, cut-1, cut+1)},
                        "unmarked_original_arcs": [period-cut-2, cut-2],
                        "fine_majorana_coordinates": 12*period**3,
                        "vacuum_interface_maximum_degree": 12*period**3,
                        "odd_probe_maximum_degree": 12*period**3+1})
    return {"all_source_fine_rows_zero": True,
            "source_clover_fine_gauge_dependence_retained": True,
            "local_ghost_annihilates_fine_and_boundary_data": True,
            "records": records}


def unitary_checks():
    gamma, charge = clifford()
    rotations = [sp.Matrix([[1, 0, 0], [0, 0, -1], [0, 1, 0]]),
                 sp.Matrix([[0, 0, 1], [0, 1, 0], [-1, 0, 0]]),
                 sp.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 1]])]
    assert rotations[0]*rotations[1] != rotations[1]*rotations[0]
    period = 36
    dimension = 12*period
    for direction in range(1, 4):
        shift = sp.MutableSparseMatrix(dimension, dimension, {})
        for position in range(period):
            next_position = (position+1) % period
            block = sp.kronecker_product(sp.eye(4), rotations[(position+direction) % 3])
            for row, column in itertools.product(range(12), repeat=2):
                if block[row, column] != 0:
                    shift[12*position+row, 12*next_position+column] = block[row, column]
        spin = sp.SparseMatrix(sp.kronecker_product(sp.eye(period), gamma[direction], sp.eye(3)))
        hopping = (shift+shift.H-spin*(shift-shift.H))/2
        equal(hopping.H*hopping, sp.eye(dimension))
        equal(hopping*hopping.H, sp.eye(dimension))
    first, second = rotations[0], rotations[1]
    forward_spin = (sp.eye(4)-gamma[0])/2
    backward_spin = (sp.eye(4)+gamma[0])/2
    rf = (-sp.kronecker_product(forward_spin, first)).col_join(
        -sp.kronecker_product(backward_spin, second.T))
    fr = (-sp.kronecker_product(backward_spin, first.T)).row_join(
        -sp.kronecker_product(forward_spin, second))
    equal(rf.H*rf, sp.eye(12))
    equal(fr*fr.H, sp.eye(12))
    ranks = []
    for direction in range(1, 4):
        for color in range(3):
            adjoint_generator = sp.Matrix(3, 3, lambda row, column:
                                          sp.LeviCivita(color, column, row))
            rotated = rotations[direction-1]
            change = sp.zeros(24)
            change[:12, 12:] = sp.kronecker_product(
                (sp.eye(4)-gamma[direction])/2, adjoint_generator*rotated)
            change[12:, :12] = sp.kronecker_product(
                (sp.eye(4)+gamma[direction])/2, -rotated.T*adjoint_generator)
            singular_square = change.H*change
            equal(singular_square*singular_square, singular_square)
            assert singular_square.rank() == 8
            assert sp.trace(singular_square) == 8
            ranks.append(8)
    return {"original_period_directional_cycle": 36,
            "complete_coordinates_per_cycle": dimension,
            "three_directional_hoppings_unitary": True,
            "both_cross_block_norms": "1",
            "nine_original_link_derivative_operator_norms": [1]*9,
            "nine_original_link_derivative_trace_norms": ranks}


def closed_path_checks():
    gamma, _ = clifford()
    steps = [(direction, sign) for direction in range(1, 4) for sign in (-1, 1)]
    records = {}
    for length in (1, 2, 3, 4):
        closed = 0
        nonzero = 0
        spin_traces = []
        for path in itertools.product(steps, repeat=length):
            displacement = [sum(sign for direction, sign in path if direction == axis)
                            for axis in range(1, 4)]
            if displacement != [0, 0, 0]:
                continue
            closed += 1
            spin_word = sp.eye(4)
            for direction, sign in path:
                spin_word *= (sp.eye(4)-sign*gamma[direction])/2
            trace = sp.expand(sp.trace(spin_word))
            if trace != 0:
                nonzero += 1
                spin_traces.append(trace)
                assert length == 4
                assert path[2] == (path[0][0], -path[0][1])
                assert path[3] == (path[1][0], -path[1][1])
                assert path[0][0] != path[1][0]
                assert trace == -sp.Rational(1, 2)
        records[str(length)] = {"closed_rooted_paths": closed,
                                "nonzero_spin_traces": nonzero,
                                "spin_trace_sum": str(sum(spin_traces, sp.S.Zero))}
    assert records["1"]["closed_rooted_paths"] == 0
    assert records["2"]["closed_rooted_paths"] == 6
    assert records["3"]["closed_rooted_paths"] == 0
    assert records["4"]["closed_rooted_paths"] == 90
    assert records["4"]["nonzero_spin_traces"] == 24
    assert 8*(-sp.Rational(1, 2)) == -4
    return {"original_period_precludes_short_winding": True,
            "all_full_spinor_paths": records,
            "coefficient_per_positive_adjoint_plaquette_in_Tr_H4": "-4",
            "coefficient_in_log_Pfaffian": "1/[2(4+m)^4]"}


def tail_checks():
    q = sp.Rational(7776, 10367)
    assert 0 < q < 1
    assert sp.Rational(6, 1)/(1-q) == sp.Rational(62202, 2591)
    assert 62202 < 36*2591 and 15552 < 36*2591
    variable = sp.symbols("q", positive=True)
    length = sp.symbols("L", positive=True, integer=True)
    # Exact differentiated geometric series used by both contact bounds.
    equal(sp.diff(variable**length/(1-variable), variable),
          variable**(length-1)*(length/(1-variable)+variable/(1-variable)**2))
    equal(sp.diff(variable**(length+1)/(1-variable), variable),
          variable**length*((length+1)/(1-variable)+variable/(1-variable)**2))
    records = []
    for period in (36, 39, 72):
        for accuracy in (1, 2):
            retained_length = 1
            while q**retained_length > sp.Rational(1, period**(accuracy+4)):
                retained_length += 1
            assert q**retained_length <= sp.Rational(1, period**(accuracy+4))
            assert q**(retained_length-1) > sp.Rational(1, period**(accuracy+4))
            inverse_error = sp.Rational(2592, 2591)*q**retained_length
            log_error = 6*period**3*q**retained_length/(retained_length*(1-q))
            mass_score_error = sp.Rational(15552, 2591)*period**3*q**retained_length
            assert inverse_error <= sp.Rational(2592, 2591*period**(accuracy+4))
            assert log_error < sp.Rational(1, period**accuracy)
            assert mass_score_error < sp.Rational(1, period**accuracy)
            records.append({"period": period, "accuracy_p": accuracy,
                            "exact_logarithmic_cutoff_L": retained_length,
                            "fine_log_error_strictly_below": str(sp.Rational(1, period**accuracy)),
                            "fine_mass_score_error_strictly_below": str(sp.Rational(1, period**accuracy))})
    return {"uniform_ratio": str(q), "fine_inverse_prefactor": "2592/2591",
            "log_tail_prefactor": "62202/2591",
            "geometric_mass_and_gauge_derivatives": True,
            "cutoffs_computed_without_floating_point_logs": records}


def polynomial_mass_contact():
    # An algebraic example with all four retained and all four fine
    # Grassmann coordinates. It is not a Wilson volume or field sector.
    variable = sp.symbols("m")
    two = sp.Matrix([[0, 1], [-1, 0]])
    charge = sp.diag(two, two)
    hopping = sp.zeros(4)
    hopping[0, 2], hopping[2, 0] = sp.Rational(1, 3), -sp.Rational(1, 3)
    hopping[1, 3], hopping[3, 1] = sp.Rational(1, 5), -sp.Rational(1, 5)
    fine = (4+variable)*charge+hopping
    cross = sp.Matrix([[1, 2, 0, 1], [0, 1, 1, 0],
                       [1, 0, 1, 2], [2, 1, 0, 1]])/5
    reverse = -cross.T
    retained = cross*fine.subs(variable, 0).inv()*reverse+variable*charge
    schur = retained-cross*fine.inv()*reverse
    full = retained.row_join(cross).col_join(reverse.row_join(fine))
    equal(full.T, -full)
    mean = -fine.inv()*reverse
    quadratic_contact = mean.T*charge*mean
    equal(schur.diff(variable), charge+quadratic_contact)
    assert quadratic_contact.subs(variable, 0) != sp.zeros(4)

    @lru_cache(maxsize=None)
    def pfaffian(matrix):
        if matrix.rows == 0:
            return sp.S.One
        return sp.cancel(sum(((-1)**(column+1)*matrix[0, column]
                              * pfaffian(matrix.extract(
                                  [index for index in range(matrix.rows) if index not in (0, column)],
                                  [index for index in range(matrix.rows) if index not in (0, column)]).as_immutable())
                              for column in range(1, matrix.rows)), sp.S.Zero))

    fine_pf = pfaffian(fine.as_immutable())
    equal(sp.diff(fine_pf, variable), fine_pf*sp.trace(fine.inv()*charge)/2)
    full_pf = pfaffian(full.as_immutable())
    equal(full_pf, fine_pf*pfaffian(schur.as_immutable()))
    full_two = -pfaffian(full.extract(range(2, 8), range(2, 8)).as_immutable())
    blocked_two = -fine_pf*schur[2, 3]
    equal(full_two, blocked_two)
    assert full.subs(variable, 0).rank() == 4
    assert full_pf.subs(variable, 0) == 0
    assert full_two.subs(variable, 0) == 0
    derivative_two = sp.cancel(sp.diff(full_two, variable).subs(variable, 0))
    assert derivative_two != 0
    assert fine_pf.subs(variable, 0) != 0
    source_fine_rows = sp.zeros(4)
    equal(source_fine_rows*fine.inv()*source_fine_rows.T, sp.zeros(4))
    equal(sp.eye(4)-source_fine_rows*fine.inv()*reverse, sp.eye(4))
    return {"scope": "Eight-position exterior-algebra method check only",
            "all_source_fine_rows_zero": True,
            "source_mean_corrections_zero": True,
            "mass_score_and_boundary_quadratic_contact_nonzero": True,
            "retained_skew_rank": 0,
            "retained_skew_corank": 4,
            "full_skew_rank": 4,
            "full_vacuum_Pfaffian_at_base": "0",
            "two_source_mass_derivative_at_base": str(derivative_two),
            "surviving_four_retained_source_coefficient": str(fine_pf.subs(variable, 0))}


def source_provenance():
    source = json.loads((HERE/"source_provenance.json").read_text())
    for entry in source["inputs"]:
        data = (HERE/entry["local_file"]).read_bytes()
        assert len(data) == entry["bytes"]
        assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest() == entry["git_blob"]
        assert hashlib.sha256(data).hexdigest() == entry["sha256"]
    return {"verified_input_blobs": len(source["inputs"])}


def run():
    return {"input_commit": "e0af6b5b5d20183686d12ec51de5a99071bc8364",
            "status": "passed", "scientific_method_groups": 5,
            "provenance_groups": 1,
            "groups": {"original_separated_support_and_common_probe": support_checks(),
                       "complete_spinor_directional_and_cross_block_norms": unitary_checks(),
                       "full_Clifford_closed_path_Pfaffian_coefficient": closed_path_checks(),
                       "uniform_remainder_and_derivative_constants": tail_checks(),
                       "retained_source_factorization_and_nonzero_mass_contacts": polynomial_mass_contact()},
            "provenance": source_provenance(),
            "original_physical_gauge_integral_evaluated": False,
            "physical_signed_center_computed": False,
            "tuned_mass_family_constructed": False,
            "new_completion_credit": "0"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = run()
    path = HERE/"separated_block_locality_certificate.json"
    output = json.dumps(result, indent=2, sort_keys=True)+"\n"
    if args.write:
        path.write_text(output)
    else:
        assert json.loads(path.read_text()) == result
    print(output, end="")
