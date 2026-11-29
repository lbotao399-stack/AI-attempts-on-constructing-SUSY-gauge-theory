#!/usr/bin/env python3
"""Exact structural checks for the full-source conditional bond obstruction.

These tests do not evaluate the physical interacting integral, repeat the
degree-thirteen selected-bond integration, or prove a physical relative bound.
"""
from pathlib import Path
import hashlib
import json
import sympy as sp

HERE = Path(__file__).resolve().parent
REPOSITORY = HERE.parents[5]
I = sp.I
ID2 = sp.eye(2)
SIGMA = [
    sp.Matrix([[0, 1], [1, 0]]),
    sp.Matrix([[0, -I], [I, 0]]),
    sp.diag(1, -1),
]
GENERATORS = [-I * s / 2 for s in SIGMA]


def adjoint(matrix):
    return sp.Matrix(3, 3, lambda j, k:
        sp.expand(-2 * sp.trace(GENERATORS[j] * matrix
                              * GENERATORS[k] * matrix.conjugate().T)))


def check_complete_center_parity():
    q = sp.symbols("q0:4", real=True)
    link = q[0] * ID2 + sum((I*q[k+1]*SIGMA[k] for k in range(3)),
                           sp.zeros(2))
    assert adjoint(link) == adjoint(-link)
    gamma0 = sp.diag(1, 1, -1, -1)
    gammas = [sp.BlockMatrix([[sp.zeros(2), I*s],
                             [-I*s, sp.zeros(2)]]).as_explicit()
              for s in SIGMA]
    charge = gamma0 * gammas[1]
    hop_cases = 0
    for gamma in gammas:
        block = sp.kronecker_product(charge*(sp.eye(4)-gamma),
                                     adjoint(link))
        flipped = sp.kronecker_product(charge*(sp.eye(4)-gamma),
                                       adjoint(-link))
        entire = sp.BlockMatrix([[sp.zeros(12), block],
                                 [-block.T, sp.zeros(12)]]).as_explicit()
        entire_flipped = sp.BlockMatrix([[sp.zeros(12), flipped],
                                         [-flipped.T, sp.zeros(12)]]).as_explicit()
        assert entire == entire_flipped
        assert entire + entire.T == sp.zeros(24)
        hop_cases += 1
    earlier, later = ID2, I * SIGMA[2]
    outgoing = link * earlier.conjugate().T + later * link.conjugate().T
    incoming = earlier.conjugate().T * link + link.conjugate().T * later
    outgoing_flipped = -link * earlier.conjugate().T - later * link.conjugate().T
    incoming_flipped = -earlier.conjugate().T * link - link.conjugate().T * later
    parity_cases = 0
    for generator in GENERATORS:
        for current, flipped in [(outgoing, outgoing_flipped),
                                  (incoming, incoming_flipped)]:
            assert sp.expand(sp.trace(generator*(current+flipped))) == 0
            parity_cases += 1
    for j, generator in enumerate(GENERATORS):
        assert sp.trace(generator*later*earlier.conjugate().T) == int(j == 2)
        assert sp.trace(generator*earlier.conjugate().T*later) == int(j == 2)
    return {
        "original_endpoint_spin_color_dimension": 24,
        "complete_directed_hop_center_parity_cases": hop_cases,
        "adjacent_orientation_color_parity_cases": parity_cases,
        "nonzero_long_orientation_color_cases": 6,
        "full_source_evenness_input": "Every full B_m and A_can entry uses Ad(W_e)",
        "original_density_replaced_by_constant": False,
    }


def shifted(site, axis, amount, period):
    out = list(site)
    out[axis] = (out[axis]+amount) % period
    return tuple(out)


def check_original_lattice_staples():
    cases = 0
    scalar_cancellations = 0
    sample_links = [
        ID2, -ID2, I*SIGMA[0], I*SIGMA[1], I*SIGMA[2],
        (ID2 + I*SIGMA[0] + I*SIGMA[1] + I*SIGMA[2])/2,
    ]
    for period in [36, 39]:
        for site in [(0, 0, 0), (period-1, period-1, period-1)]:
            for direction in range(3):
                transverse = [k for k in range(3) if k != direction]
                j, k = transverse
                keys = [
                    (shifted(site, j, 1, period), direction),
                    (shifted(site, j, -1, period), direction),
                    (shifted(site, k, 1, period), direction),
                    (shifted(site, k, -1, period), direction),
                ]
                assert len(set(keys)) == 4
                assert (site, direction) not in keys
                values = [-ID2, -I*SIGMA[2], ID2, -ID2]
                assigned = dict(zip(keys, values))
                def gauge(at, axis):
                    return assigned.get((at, axis), ID2)
                staples = []
                for axis in transverse:
                    forward = (gauge(site, axis)
                               * gauge(shifted(site, axis, 1, period), direction)
                               * gauge(shifted(site, direction, 1, period), axis).H)
                    back_site = shifted(site, axis, -1, period)
                    backward = (gauge(back_site, axis).H
                                * gauge(back_site, direction)
                                * gauge(shifted(back_site, direction, 1, period), axis))
                    staples += [forward, backward]
                assert staples == values
                assert ID2 + I*SIGMA[2] + sum(staples, sp.zeros(2)) == sp.zeros(2)
                cases += 1
                for link in sample_links:
                    assert (link.H*link).applyfunc(sp.simplify) == ID2
                    assert sp.simplify(link.det()) == 1
                    six_trace_sum = (sp.trace(link)/2
                                     + sp.trace(link.H*I*SIGMA[2])/2
                                     + sum(sp.trace(link*staple.H)/2
                                           for staple in staples))
                    assert sp.simplify(six_trace_sum) == 0
                    scalar_cancellations += 1
    return {
        "periods": [36, 39],
        "original_directions": 3,
        "bulk_and_periodic_seam_assignments": cases,
        "four_original_staples_per_case": 4,
        "all_six_Wilson_trace_cancellations": scalar_cancellations,
        "selected_scalar_weight": "exp(-6 beta)",
        "physical_coupling_restricted_or_averaged": False,
    }


def single(state, mode, dagger):
    occupied = bool(state & (1 << mode))
    if occupied == dagger:
        return None
    sign = -1 if (state & ((1 << mode)-1)).bit_count() % 2 else 1
    return (state ^ (1 << mode), sign)


def apply_pair(vector, modes, dagger):
    output = {}
    for state, coefficient in vector.items():
        for mode in modes:
            result = single(state, mode, dagger)
            if result is not None:
                target, sign = result
                output[target] = output.get(target, 0) + coefficient*sign
    return {state: coefficient for state, coefficient in output.items()
            if coefficient}


def add(left, right):
    output = dict(left)
    for state, coefficient in right.items():
        output[state] = output.get(state, 0) + coefficient
    return {state: coefficient for state, coefficient in output.items()
            if coefficient}


def check_full_endpoint_CAR():
    mode_count = 12
    occupations = 1 << mode_count
    row_occupation_cases = 0
    for row in range(6):
        modes = (row, row+6)
        trace_adag_a = 0
        for state in range(occupations):
            vector = {state: 1}
            annihilated = apply_pair(vector, modes, False)
            created = apply_pair(vector, modes, True)
            assert apply_pair(annihilated, modes, False) == {}
            assert apply_pair(created, modes, True) == {}
            aa_dag = apply_pair(created, modes, False)
            adag_a = apply_pair(annihilated, modes, True)
            assert add(aa_dag, adag_a) == {state: 2}
            trace_adag_a += adag_a.get(state, 0)
            row_occupation_cases += 1
        assert trace_adag_a == occupations
    return {
        "canonical_endpoint_modes": mode_count,
        "all_occupations": occupations,
        "original_two_spinor_three_color_rows": 6,
        "row_occupation_cases": row_occupation_cases,
        "both_coherent_orders": True,
        "nilpotence_and_full_anticommutator": "A^2=0; (A dagger)^2=0; {A,A dagger}=2I",
        "operator_norm_squared": 2,
        "spectator_modes_in_analytic_proof": "All original remaining modes retained",
    }


def main():
    registry = json.loads((HERE/"source_registry.json").read_text())
    for record in registry["sources"]:
        data = (REPOSITORY/record["repository_path"]).read_bytes()
        blob = hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
        assert blob == record["git_blob_sha"], record["repository_path"]
    results = []
    for name, operation in [
        ("complete_source_center_parity", check_complete_center_parity),
        ("realizable_zero_total_staple", check_original_lattice_staples),
        ("complete_endpoint_source_nonvanishing", check_full_endpoint_CAR),
    ]:
        results.append({"name": name, "passed": True, "details": operation()})
    receipt = {
        "input_commit": "aadf154f3f196d5ba04925707a48645b90bbc83a",
        "input_tree": "f6f28c28b150fcd827329b49a84d26d7659775fb",
        "human_operator": "Li Botao",
        "actual_ai_system": "GPT-6 Astra Pro",
        "author": "/root/linked_comparison",
        "exact_check_groups": len(results),
        "development_correction": "The first checker run compared an unsimplified rational quaternion matrix product directly with I; exact symbolic simplification was added before this equality test. No scientific identity changed.",
        "results": results,
        "proof_sha256": hashlib.sha256((HERE/"full_source_bond_comparison_obstruction.md").read_bytes()).hexdigest(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "conditional_full_source_bond_comparison_obstructed": True,
        "whole_physical_current_relative_estimate_proved": False,
        "whole_physical_current_relative_estimate_disproved": False,
        "interacting_compact_gauge_integral_executed": False,
        "selected_bond_degree_thirteen_integration_repeated": False,
        "positive_signed_probability_functional_assumed": False,
        "formal_proof_kernel_verification": False,
        "score_increment": "0",
    }
    (HERE/"full_source_bond_comparison_checks.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True)+"\n")
    print(json.dumps({"passed": True, "exact_check_groups": len(results),
                      "physical_relative_bound_proved": False}))


if __name__ == "__main__":
    main()

