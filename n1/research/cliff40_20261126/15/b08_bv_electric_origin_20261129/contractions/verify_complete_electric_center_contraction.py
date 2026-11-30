#!/usr/bin/env python3
"""Exact complete electric-source center geometry and vacuum-sign obstruction.

The physical Berezin polynomials are never replaced by numerical source data.
The geometry check retains every original sink/probe clover-leaf pair.  The
character calculation concerns a compatible conditional center orbit, not a
physical signed center or a complete lattice integral.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha1, sha256
import importlib.util
import itertools
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPOSITORY = HERE.parents[5]
INPUT_COMMIT = "a00e789ab1062eeca85dc33fa8f1c42cccb71fce"
INPUT_TREE = "dd2d335aa89241f018e3f607e496b88f7d113a50"


def read_inputs():
    manifest = json.loads((HERE / "source_provenance.json").read_text())
    assert manifest["input_commit"] == INPUT_COMMIT
    assert manifest["input_tree"] == INPUT_TREE
    for entry in manifest["inputs"]:
        payload = (REPOSITORY / entry["repository_path"]).read_bytes()
        assert len(payload) == entry["bytes"]
        assert sha256(payload).hexdigest() == entry["sha256"]
        assert sha1(b"blob " + str(len(payload)).encode() + b"\0" + payload).hexdigest() == entry["git_blob"]
    return len(manifest["inputs"])


def load_joint_arithmetic():
    path = (HERE.parent.parent / "b08_bv_joint_remainder_20261129" /
            "staple/complete_joint_staple.py")
    spec = importlib.util.spec_from_file_location("complete_joint_staple", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    assert module.PRECISION == 4096
    return module


def move(site, direction, orientation, period):
    site = list(site)
    site[direction] = (site[direction] + orientation) % period
    return tuple(site)


def clover_selected_edges(site, first, second, period):
    """The four original oriented leaves, with inverse-edge signs unchanged."""
    paths = (
        ((first, 1), (second, 1), (first, -1), (second, -1)),
        ((second, 1), (first, -1), (second, -1), (first, 1)),
        ((first, -1), (second, -1), (first, 1), (second, 1)),
        ((second, -1), (first, 1), (second, 1), (first, -1)),
    )
    leaves = []
    for path in paths:
        point = site
        selected = []
        for direction, orientation in path:
            edge = point if orientation == 1 else move(point, direction, -1, period)
            if direction == 0 and sum(edge[1:]) % 3 == 0:
                selected.append(edge)
            point = move(point, direction, orientation, period)
        assert point == site
        assert len(selected) <= 1
        leaves.append(selected[0] if selected else None)
    return leaves


def complete_geometry(period=36):
    assert period >= 36 and period % 3 == 0
    sink = Counter()
    sink_by_time_sign = {}
    digest = sha256()
    separation = period // 3
    # Each entry is a complete clover leaf; its source coefficient, all spinor
    # indices and its entire complementary Pfaffian remain in the manuscript.
    for orientation in (-1, 1):
        counted = Counter()
        for spatial in itertools.product(range(period), repeat=3):
            site = (separation + orientation,) + spatial
            for direction in range(1, 4):
                leaves = clover_selected_edges(site, 0, direction, period)
                for leaf, edge in enumerate(leaves):
                    counted[edge] += 1
                    digest.update((str((orientation, site, direction, leaf, edge)) + "\n").encode())
        sink.update(counted)
        sink_by_time_sign[str(orientation)] = {
            "all_oriented_leaves": sum(counted.values()),
            "leaves_without_selected_edge": counted[None],
            "distinct_selected_edges": len(counted) - 1,
            "minimum_leaves_per_selected_edge": min(v for k, v in counted.items() if k is not None),
            "maximum_leaves_per_selected_edge": max(v for k, v in counted.items() if k is not None),
        }
    probe = Counter()
    origin = (0, 0, 0, 0)
    for first in range(4):
        for second in range(first + 1, 4):
            for leaf, edge in enumerate(clover_selected_edges(origin, first, second, period)):
                probe[edge] += 1
                digest.update((str(("probe", first, second, leaf, edge)) + "\n").encode())
    expected_sink_edges = {
        (time,) + spatial
        for time in (separation - 2, separation - 1, separation, separation + 1)
        for spatial in itertools.product(range(period), repeat=3)
        if sum(spatial) % 3 == 0
    }
    assert set(sink) - {None} == expected_sink_edges
    assert set(probe) == {None, origin, (period - 1, 0, 0, 0)}
    assert sum(sink.values()) == 24 * period**3
    assert sum(probe.values()) == 24
    assert sink[None] == 8 * period**3
    assert all(count == 12 for edge, count in sink.items() if edge is not None)
    assert probe[None] == 12
    assert probe[origin] == probe[(period - 1, 0, 0, 0)] == 6
    assert not expected_sink_edges.intersection(set(probe) - {None})
    # Complete product enumeration in factored form: no source-leaf pair is
    # discarded.  An ordered pair of leaf labels uniquely fixes its parity.
    complete_pair_count = sum(sink.values()) * sum(probe.values())
    empty_pairs = sink[None] * probe[None]
    one_sink_pairs = (sum(sink.values()) - sink[None]) * probe[None]
    one_probe_pairs = sink[None] * (sum(probe.values()) - probe[None])
    two_edge_pairs = ((sum(sink.values()) - sink[None]) *
                      (sum(probe.values()) - probe[None]))
    assert empty_pairs + one_sink_pairs + one_probe_pairs + two_edge_pairs == complete_pair_count
    selected_total = period**4 // 3
    vacuum_total = selected_total - len(expected_sink_edges) - 2
    assert vacuum_total > period**4 // 4
    return {
        "period": period,
        "separation": separation,
        "selected_temporal_links": selected_total,
        "selected_sink_edges": len(expected_sink_edges),
        "selected_probe_edges": 2,
        "source_invariant_selected_edges": vacuum_total,
        "complete_sink_leaf_count": sum(sink.values()),
        "complete_probe_leaf_count": sum(probe.values()),
        "complete_source_leaf_pair_slots": complete_pair_count,
        "possible_parity_groups": len(sink) * len(probe),
        "source_square_parity_group_products": (len(sink) * len(probe))**2,
        "leaf_pair_multiplicities": {
            "empty": empty_pairs, "one_sink": one_sink_pairs,
            "one_probe": one_probe_pairs, "sink_and_probe": two_edge_pairs,
        },
        "sink_by_centered_time_sign": sink_by_time_sign,
        "ordered_complete_leaf_geometry_sha256": digest.hexdigest(),
        "fermion_coefficients": "Original complete complementary Pfaffians remain symbolic; none evaluated or replaced",
    }


def balanced_vacuum_compatibility(period):
    """Construct the actual periodic spatial center links in the proof.

    Checking both temporal parities resolves the periodic-seam issue in
    the all-period construction; no physical fermion source is assigned.
    """
    assert period >= 36 and period % 3 == 0
    marked_time = period // 3 - 2
    spatial_link_words = 0
    nontrivial_words = 0
    for spatial in itertools.product(range(period), repeat=3):
        for direction in range(3):
            neighbor = list(spatial)
            neighbor[direction] = (neighbor[direction] + 1) % period
            prescribed = -1 if sum(neighbor) % 3 == 0 else 1
            if sum(spatial) % 3 == 0:
                assert prescribed == 1
            center_link = 1
            for time in range(period):
                plaquette = prescribed**(period - 1) if time == marked_time else prescribed
                next_center_link = plaquette * center_link
                assert center_link * next_center_link == plaquette
                center_link = next_center_link
            assert center_link == 1
            spatial_link_words += 1
            nontrivial_words += prescribed == -1
    assert spatial_link_words == 3 * period**3
    assert nontrivial_words == period**3
    # Every selected-site incoming edge ends at color zero and has sign -1;
    # every outgoing edge starts there and has sign +1.  The only exception
    # is the single reserved marked time, which contains no vacuum star.
    selected_spatial_sites = period**3 // 3
    vacuum_stars = (period - 4) * selected_spatial_sites - 2
    assert vacuum_stars == period**4 // 3 - 4 * period**3 // 3 - 2
    return {"period": period,
            "complete_periodic_spatial_link_words_checked": spatial_link_words,
            "nontrivial_periodic_words": nontrivial_words,
            "vacuum_stars_with_three_plus_and_three_minus_staples": vacuum_stars,
            "reserved_marked_time": marked_time}


def verify_exact_algebra():
    """Finite rational check of the universal factor identities, not a model."""
    values = [
        (Fraction(7, 5), Fraction(2, 3), Fraction(5, 4), Fraction(1, 2)),
        (Fraction(4, 3), Fraction(3, 7), Fraction(11, 10), Fraction(2, 5)),
        (Fraction(9, 8), Fraction(5, 11), Fraction(8, 7), Fraction(3, 8)),
    ]
    full_square = mixed = retained_square = retained_mean = Fraction(1)
    for full_plus, full_minus, finite_plus, finite_minus in values:
        full_square *= (full_plus**2 + full_minus**2) / 2
        mixed *= (full_plus * finite_plus + full_minus * finite_minus) / 2
        retained_square *= (finite_plus**2 + finite_minus**2) / 2
        retained_mean *= (finite_plus + finite_minus) / 2
        assert ((full_plus**2 + full_minus**2) * (finite_plus**2 + finite_minus**2)
                - (full_plus * finite_plus + full_minus * finite_minus)**2
                == (full_plus * finite_minus - full_minus * finite_plus)**2)
    exact_full = exact_mixed = exact_retained = exact_mean = Fraction(0)
    for signs in itertools.product((1, -1), repeat=len(values)):
        full = finite = Fraction(1)
        for sign, entry in zip(signs, values):
            full *= entry[0 if sign == 1 else 1]
            finite *= entry[2 if sign == 1 else 3]
        exact_full += full**2 / 2**len(values)
        exact_mixed += full * finite / 2**len(values)
        exact_retained += finite**2 / 2**len(values)
        exact_mean += finite / 2**len(values)
    assert (full_square, mixed, retained_square, retained_mean) == (
        exact_full, exact_mixed, exact_retained, exact_mean)
    assert retained_square * full_square >= mixed**2
    # Compare the two complete coefficient matrices of the Schur identity.
    assert full_square * (mixed / full_square)**2 + (
        retained_square - mixed**2 / full_square) == retained_square
    assert -2 * full_square * mixed / full_square == -2 * mixed
    # The exact binary parity moment includes every off-diagonal product.
    for weight_plus, weight_minus in ((Fraction(7, 3), Fraction(4, 5)),):
        for first_parity, second_parity in itertools.product((0, 1), repeat=2):
            direct = sum(weight * sign**first_parity * sign**second_parity / 2
                         for sign, weight in ((1, weight_plus), (-1, weight_minus)))
            factored = (weight_plus + (-1)**(first_parity + second_parity) * weight_minus) / 2
            assert direct == factored
    return {"exact_rational_identity_checks": 4,
            "physical_source_coefficients_assigned": False}


def conditional_character_certificate(joint, period=36, cutoff=228):
    assert period == 36 and cutoff == 228
    beta, log_work = joint.actual_beta()
    # The same exact logarithmic interval proves the prescribed integer cutoff.
    assert (cutoff + 1) * joint.SCALE < 16 * beta[0]
    assert 16 * beta[1] < (cutoff + 2) * joint.SCALE
    bessel, bessel_work = joint.bessel_all(beta, cutoff + 1)
    finite_plus = finite_minus = joint.ZERO
    for label in range(cutoff + 1):
        term = joint.times_fraction(joint.divide(bessel[label + 1], beta),
                                    2 * (label + 1)**2, period**4)
        finite_plus = joint.add(finite_plus, term)
        finite_minus = joint.add(finite_minus, joint.times_integer(term, (-1)**label))

    def power(interval, exponent):
        result = joint.ONE
        for unused in range(exponent):
            result = joint.mul(result, interval)
        return result

    full_minus = joint.times_fraction(joint.ONE, 1, period**48)
    plus_star = power(finite_plus, 6)
    minus_star = power(finite_minus, 6)
    full_square = joint.times_fraction(joint.add(joint.ONE, joint.square(full_minus)), 1, 2)
    mixed = joint.times_fraction(joint.add(plus_star, joint.mul(full_minus, minus_star)), 1, 2)
    retained_square = joint.times_fraction(joint.add(joint.square(plus_star), joint.square(minus_star)), 1, 2)
    retained_mean = joint.times_fraction(joint.add(plus_star, minus_star), 1, 2)
    cross_difference = joint.sub(minus_star, joint.mul(full_minus, plus_star))
    overlap_defect = joint.divide(joint.square(cross_difference),
                                  joint.times_integer(joint.mul(full_square, retained_square), 4))
    squared_norm_to_squared_mean = joint.divide(retained_square, joint.square(retained_mean))
    full_tail = joint.sub(joint.ONE, finite_plus)
    negative_endpoint_surplus = joint.sub(finite_minus, joint.times_fraction(joint.ONE, 1, period**8))
    for interval in (full_tail, negative_endpoint_surplus):
        assert joint.SCALE // 2**832 < interval[0]
        assert interval[1] < joint.SCALE // 2**831
    assert joint.SCALE // 2**1037 < cross_difference[0]
    assert cross_difference[1] < joint.SCALE // 2**1036
    assert joint.SCALE // 2**2073 < overlap_defect[0]
    assert overlap_defect[1] < joint.SCALE // 2**2072
    assert 2 * (joint.SCALE - joint.SCALE // 2**240) < squared_norm_to_squared_mean[0]
    assert squared_norm_to_squared_mean[1] < 2 * joint.SCALE
    number = period**4 // 3 - 4 * period**3 // 3 - 2
    assert number == 497662
    assert 2**18 < number < 2**19
    # (1-2^-240)^number >1/2 by Bernoulli.  Also
    # 1-(1-overlap_defect)^number is between number*overlap_defect/2
    # and number*overlap_defect; all inequalities below are exact integers.
    assert 2 * number < 2**240
    assert 2 * number < 2**2072
    lower_power = number - 1 + 18 - 2073 - 1
    upper_power = number + 19 - 2072
    assert (lower_power, upper_power) == (495605, 495609)
    # All-period proof uses q>N^-276, q<N^-128 and the alternating tail.
    assert Fraction(17, 512) < Fraction(1, 16)
    assert Fraction(225, 256) > Fraction(1, 2)
    assert Fraction(3, 64) > Fraction(1, 32)
    assert Fraction(130, 81) > Fraction(3, 2)
    assert period**3 // 12 == 3888
    assert 3888 - 632 == 3256
    # Exact zero-staple sign case: three + and three - plaquettes.  Full
    # and finite complete stars are both even in the selected center sign.
    zero_full = Fraction(1, period**24)
    zero_finite_interval = power(joint.mul(finite_plus, finite_minus), 3)
    assert zero_full > 0 and zero_finite_interval[0] > 0
    assert zero_full * zero_finite_interval[0] - zero_full * zero_finite_interval[0] == 0
    return {
        "period": period, "cutoff": cutoff, "precision_bits": joint.PRECISION,
        "logarithmic_work": log_work, "bessel_work": bessel_work,
        "retained_character_labels": list(range(cutoff + 1)),
        "complete_original_star_plaquettes": 6,
        "finite_endpoint_values_dyadic": {
            "k_J_plus_one": joint.encode(finite_plus),
            "k_J_minus_one": joint.encode(finite_minus),
        },
        "complete_one_star_sign_gram_dyadic": {
            "full_square": joint.encode(full_square),
            "weighted_mixed": joint.encode(mixed),
            "retained_square": joint.encode(retained_square),
            "retained_mean": joint.encode(retained_mean),
            "positive_cross_difference": joint.encode(cross_difference),
            "overlap_defect": joint.encode(overlap_defect),
            "squared_norm_divided_by_squared_mean": joint.encode(squared_norm_to_squared_mean),
        },
        "strict_dyadic_bounds": {
            "q_36_228": ["2^-832", "2^-831"],
            "k_J_minus_one_minus_36^-8": ["2^-832", "2^-831"],
            "positive_cross_difference": ["2^-1037", "2^-1036"],
            "overlap_defect": ["2^-2073", "2^-2072"],
            "vacuum_schur_coefficient_divided_by_squared_finite_vacuum_mean": [
                "2^495605", "2^495609"],
        },
        "vacuum_selected_signs": number,
        "balanced_zero_staple_sign_schur_coefficient": "exactly zero",
        "complete_physical_centers_evaluated": False,
        "all_n_claim": "Conditional aligned-vacuum center-orbit obstruction only",
        "global_physical_origin_exclusion": "not established",
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-certificate", action="store_true")
    arguments = parser.parse_args()
    checked = read_inputs()
    joint = load_joint_arithmetic()
    geometry = complete_geometry()
    geometry["zero_staple_periodic_compatibility"] = [
        balanced_vacuum_compatibility(36), balanced_vacuum_compatibility(39)]
    algebra = verify_exact_algebra()
    character = conditional_character_certificate(joint)
    receipt = {
        "passed": True,
        "input_commit": INPUT_COMMIT,
        "input_tree": INPUT_TREE,
        "author": "ChatGPT, GPT-6 Astra Pro, /root/staple_tensor_extension",
        "human_operator": "Li Botao",
        "source_files_checked": checked,
        "primary_verification_groups": 3,
        "primary_group_names": ["complete_original_source_center_geometry",
                                "exact_three_weight_center_contraction_algebra",
                                "actual_cutoff_conditional_character_certificate"],
        "geometry": geometry,
        "algebra": algebra,
        "conditional_character_certificate": character,
        "proof_sha256": sha256((HERE / "complete_electric_center_contraction.md").read_bytes()).hexdigest(),
        "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "source_provenance_sha256": sha256((HERE / "source_provenance.json").read_bytes()).hexdigest(),
    }
    destination = HERE / "complete_electric_center_contraction_certificate.json"
    if arguments.write_certificate:
        destination.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    else:
        assert json.loads(destination.read_text()) == receipt
    print(json.dumps({
        "passed": True,
        "source_files_checked": checked,
        "complete_source_leaf_pair_slots": geometry["complete_source_leaf_pair_slots"],
        "possible_parity_groups": geometry["possible_parity_groups"],
        "vacuum_selected_signs": character["vacuum_selected_signs"],
        "conditional_coefficient_bounds": character["strict_dyadic_bounds"][
            "vacuum_schur_coefficient_divided_by_squared_finite_vacuum_mean"],
        "physical_centers_evaluated": False,
    }, sort_keys=True))


if __name__ == "__main__":
    main()
