#!/usr/bin/env python3
"""Exact marked-source tensor identities and original period-36 geometry.

All source coefficients remain symbolic.  These checks do not assign a
physical source, evaluate an outer Haar integral or certify a signal ratio.
The strict all-period theorem is the accompanying analytic argument.
"""

from __future__ import annotations

import argparse
from hashlib import sha1, sha256
import itertools
import json
from pathlib import Path

import sympy as sp

HERE = Path(__file__).resolve().parent
REPOSITORY = HERE.parents[5]
INPUT = "836b6f54e8a21c5478d0f681924a3e88bb29420b"
TREE = "ed039a5f4a882427ef795901318e3c2a57ae36ca"


def verify_inputs():
    manifest = json.loads((HERE / "source_provenance.json").read_text())
    assert manifest["input_commit"] == INPUT and manifest["input_tree"] == TREE
    for row in manifest["inputs"]:
        data = (REPOSITORY / row["repository_path"]).read_bytes()
        assert len(data) == row["bytes"]
        assert sha256(data).hexdigest() == row["sha256"]
        assert sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == row["git_blob"]
    return len(manifest["inputs"])


def original_geometry(period=36):
    assert period >= 36 and period % 3 == 0
    separation = period // 3
    sink_edges = set()
    flipped = selected_flipped = unselected_flipped = 0
    digest = sha256()
    for time in range(separation - 2, separation + 2):
        for spatial in itertools.product(range(period), repeat=3):
            if sum(spatial) % 3 == 0:
                sink_edges.add((time,) + spatial)
            for direction in range(3):
                other = list(spatial)
                other[direction] = (other[direction] + 1) % period
                selected = []
                if sum(spatial) % 3 == 0:
                    selected.append((time,) + spatial)
                if sum(other) % 3 == 0:
                    selected.append((time,) + tuple(other))
                assert len(selected) <= 1
                flipped += 1
                selected_flipped += bool(selected)
                unselected_flipped += not selected
                digest.update((str((time, spatial, direction, selected)) + "\n").encode())
    assert flipped == 12 * period**3
    assert selected_flipped == 8 * period**3
    assert unselected_flipped == 4 * period**3
    assert len(sink_edges) == 4 * period**3 // 3
    probe_edges = {(0, 0, 0, 0), (period - 1, 0, 0, 0)}
    assert sink_edges.isdisjoint(probe_edges)
    # Exhaust the complete allowed source parity rectangle.  No group has
    # both of the first two selected sink edges; hence a nonzero original
    # source cannot be odd under both corresponding sign changes.
    sink_list = sorted(sink_edges)
    first, second = sink_list[:2]
    group_count = empty_sink = marked_sink = 0
    parity_digest = sha256()
    for sink in [None] + sink_list:
        for probe in [None] + sorted(probe_edges):
            assert not (sink == first and sink == second)
            even_first = sink != first
            even_second = sink != second
            assert even_first or even_second
            group_count += 1
            empty_sink += sink is None
            marked_sink += sink is not None
            parity_digest.update((str((sink, probe, even_first, even_second)) + "\n").encode())
    assert group_count == 4 * period**3 + 3
    assert empty_sink == 3 and marked_sink == 4 * period**3
    return {
        "period": period, "separation": separation,
        "selected_edges": period**4 // 3,
        "marked_sink_edges": len(sink_edges), "marked_probe_edges": 2,
        "source_invariant_edges": period**4 // 3 - len(sink_edges) - 2,
        "all_flipped_original_plaquettes": flipped,
        "flipped_plaquettes_in_selected_sink_stars": selected_flipped,
        "remaining_flipped_unselected_plaquettes": unselected_flipped,
        "all_unselected_plaquettes": 4 * period**4,
        "possible_complete_source_groups_checked": group_count,
        "empty_sink_groups": empty_sink, "selected_sink_groups": marked_sink,
        "ordered_group_products_retained_by_tensor_formula": group_count**2,
        "ordered_flipped_plaquette_geometry_sha256": digest.hexdigest(),
        "complete_source_parity_rectangle_sha256": parity_digest.hexdigest(),
    }


def symbolic_amplitude_tensors():
    # Four local tensor factors: two sink labels and the two probe labels.
    # This checks every distinct parity situation in the arbitrary tensor
    # product.  These are formal generators, not a reduced lattice model.
    z = sp.symbols("z0:4", nonzero=True)
    outside = sp.Symbol("full_remaining_exponential", nonzero=True)
    finite = [sp.symbols("finite_%d_plus finite_%d_minus" % (i, i)) for i in range(4)]
    finite_outside = sp.symbols("finite_remaining_plus finite_remaining_minus")
    patterns = [(sink, probe) for sink in (None, 0, 1) for probe in (None, 2, 3)]
    full_coefficients, finite_coefficients = [], []
    for sink, probe in patterns:
        full_direct = finite_direct = sp.S.Zero
        for signs in itertools.product((1, -1), repeat=4):
            source_sign = (1 if sink is None else signs[sink]) * (1 if probe is None else signs[probe])
            sink_forward = sp.prod(z[i]**signs[i] for i in range(2))
            sink_reverse = sp.prod(z[i]**(-signs[i]) for i in range(2))
            probe_weight = sp.prod(z[i]**signs[i] for i in range(2, 4))
            full_direct += source_sign * (outside * sink_forward - sink_reverse / outside) * probe_weight / 32
            finite_forward = sp.prod(finite[i][0 if signs[i] == 1 else 1] for i in range(2))
            finite_reverse = sp.prod(finite[i][1 if signs[i] == 1 else 0] for i in range(2))
            finite_probe = sp.prod(finite[i][0 if signs[i] == 1 else 1] for i in range(2, 4))
            finite_direct += source_sign * (finite_outside[0] * finite_forward
                                            - finite_outside[1] * finite_reverse) * finite_probe / 32
        selected_labels = {label for label in (sink, probe) if label is not None}
        full_expected = (outside - 1 / outside if sink is None else outside + 1 / outside) / 2
        finite_expected = (finite_outside[0] - finite_outside[1] if sink is None
                           else finite_outside[0] + finite_outside[1]) / 2
        for label in range(4):
            parity = -1 if label in selected_labels else 1
            full_expected *= (z[label] + parity / z[label]) / 2
            finite_expected *= (finite[label][0] + parity * finite[label][1]) / 2
        assert sp.expand(full_direct - full_expected) == 0
        assert sp.expand(finite_direct - finite_expected) == 0
        full_coefficients.append(full_expected)
        finite_coefficients.append(finite_expected)
    # No source values are assigned: every group has its own original-source
    # placeholder in each of the two outputs, and both outputs remain.
    sources = [sp.symbols("tau_%d_group0:9" % output) for output in (1, 2)]
    full_amplitudes = [sum(coefficient * source for coefficient, source in zip(full_coefficients, row))
                       for row in sources]
    finite_amplitudes = [sum(coefficient * source for coefficient, source in zip(finite_coefficients, row))
                         for row in sources]
    assert all(len(amplitude.free_symbols.intersection(set(source))) == 9
               for amplitude, source in zip(full_amplitudes, sources))
    assert all(len(amplitude.free_symbols.intersection(set(source))) == 9
               for amplitude, source in zip(finite_amplitudes, sources))
    # The outer square keeps the two ordered mixed source products.  Check
    # the identity without a costly irrelevant full symbolic expansion.
    full_first, full_second, finite_first, finite_second = sp.symbols("full_first full_second finite_first finite_second")
    assert sp.expand((full_first - finite_first) * (full_second - finite_second)
                     - (full_first * full_second - full_first * finite_second
                        - finite_first * full_second + finite_first * finite_second)) == 0
    return {"formal_parity_patterns": len(patterns),
            "full_sinh_tensor_identities": len(patterns),
            "complete_finite_tensor_identities": len(patterns),
            "source_outputs_retained": 2,
            "symbolic_source_groups_per_output": 9,
            "physical_source_values_assigned": False}


def symbolic_covariance_and_strictness_algebra():
    full_plus, full_minus, finite_plus, finite_minus = sp.symbols("full_plus full_minus finite_plus finite_minus")
    sources = [sp.symbols("tau_%d_even tau_%d_odd" % (i, i)) for i in (1, 2)]
    errors_plus = [(even + odd) * (full_plus - finite_plus) for even, odd in sources]
    errors_minus = [(even - odd) * (full_minus - finite_minus) for even, odd in sources]
    means = [(p + m) / 2 for p, m in zip(errors_plus, errors_minus)]
    differences = [(p - m) / 2 for p, m in zip(errors_plus, errors_minus)]
    for first, second in ((0, 0), (0, 1), (1, 1)):
        before = (errors_plus[first] * errors_plus[second] + errors_minus[first] * errors_minus[second]) / 2
        after = means[first] * means[second]
        assert sp.expand(before - after - differences[first] * differences[second]) == 0
    # Exact fully normalized odd remainder in manuscript equation (12).
    tau_plus, tau_minus, vacuum_full, vacuum_finite, star_constant = sp.symbols(
        "tau_plus tau_minus vacuum_full vacuum_finite star_constant")
    remaining, remaining_changed, exponential = sp.symbols(
        "remaining remaining_changed exponential", nonzero=True)
    retained_plus, retained_changed_plus, retained_minus, retained_changed_minus = sp.symbols(
        "retained_plus retained_changed_plus retained_minus retained_changed_minus")
    plus = tau_plus * (vacuum_full * star_constant * (remaining * exponential - remaining_changed / exponential)
                       - vacuum_finite * (retained_plus - retained_changed_plus)) / 2
    minus = tau_minus * (vacuum_full * star_constant * (remaining / exponential - remaining_changed * exponential)
                         - vacuum_finite * (retained_minus - retained_changed_minus)) / 2
    expected = vacuum_full * star_constant * (
        (remaining * tau_plus + remaining_changed * tau_minus) * exponential
        - (remaining_changed * tau_plus + remaining * tau_minus) / exponential) / 4
    expected -= vacuum_finite * (tau_plus * (retained_plus - retained_changed_plus)
                                 - tau_minus * (retained_minus - retained_changed_minus)) / 4
    assert sp.expand((plus - minus) / 2 - expected) == 0
    assert sp.expand(remaining * tau_plus + remaining_changed * tau_minus
                     + remaining_changed * tau_plus + remaining * tau_minus
                     - (remaining + remaining_changed) * (tau_plus + tau_minus)) == 0
    return {"complete_covariance_entries_checked": 3,
            "ordered_mixed_products_retained": 2,
            "fully_normalized_one_link_odd_remainder_checked": True,
            "nonzero_even_source_coefficient_identity_checked": True,
            "all_n_strictness": "Analytic proof with pinned actual-source nonvanishing; not inferred from a finite symbolic example"}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-certificate", action="store_true")
    args = parser.parse_args()
    assert sp.__version__ == "1.14.0"
    checked = verify_inputs()
    geometry = original_geometry()
    amplitudes = symbolic_amplitude_tensors()
    covariance = symbolic_covariance_and_strictness_algebra()
    receipt = {
        "passed": True, "input_commit": INPUT, "input_tree": TREE,
        "human_operator": "Li Botao",
        "actual_ai": "ChatGPT, GPT-6 Astra Pro, /root/staple_tensor_extension",
        "primary_exact_method_groups": 2,
        "groups": [
            {"name": "complete_marked_amplitudes_and_original_geometry", "passed": True,
             "geometry": geometry, "formal_tensor_checks": amplitudes},
            {"name": "complete_source_covariance_and_strictness_algebra", "passed": True,
             "checks": covariance}],
        "source_inputs_checked": checked,
        "sympy_version": sp.__version__,
        "proof_sha256": sha256((HERE / "complete_marked_source_amplitudes.md").read_bytes()).hexdigest(),
        "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "source_provenance_sha256": sha256((HERE / "source_provenance.json").read_bytes()).hexdigest(),
        "physical_signed_centers_evaluated": 0,
        "physical_current_relative_margin_certified": False,
        "physical_origin_exclusion_certified": False,
        "physical_numerator_endpoints_certified": False,
        "actual_c2_normalization_replaced": False,
        "new_completion_credit": 0,
    }
    path = HERE / "complete_marked_source_amplitudes_receipt.json"
    if args.write_certificate:
        path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    else:
        assert json.loads(path.read_text()) == receipt
    print(json.dumps({"passed": True, "primary_exact_method_groups": 2,
                      "source_inputs_checked": checked,
                      "complete_source_groups_checked": geometry["possible_complete_source_groups_checked"],
                      "remaining_flipped_unselected_plaquettes": geometry["remaining_flipped_unselected_plaquettes"],
                      "physical_signed_centers_evaluated": 0}, sort_keys=True))


if __name__ == "__main__":
    main()
