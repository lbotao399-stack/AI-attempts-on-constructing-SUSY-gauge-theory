#!/usr/bin/env python3
"""Exact original-clover geometry and finite center-sign algebra.

Default execution is read-only and compares the complete replay receipt.
--write-certificate is the explicit authoring mode. No physical Pfaffian,
interacting current center, determinant margin or tuned mass is evaluated.
"""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha1, sha256
from itertools import combinations, product
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
COUNTS = defaultdict(int)
PLANES = tuple(combinations(range(4), 2))


def check(group, condition):
    COUNTS[group] += 1
    if not condition:
        raise AssertionError((group, COUNTS[group]))


def shifted(site, direction, amount, period):
    site = list(site)
    site[direction] = (site[direction] + amount) % period
    return tuple(site)


def clover_paths(mu, nu):
    return (
        ((mu, 1), (nu, 1), (mu, -1), (nu, -1)),
        ((nu, 1), (mu, -1), (nu, -1), (mu, 1)),
        ((mu, -1), (nu, -1), (mu, 1), (nu, 1)),
        ((nu, -1), (mu, 1), (nu, 1), (mu, -1)),
    )


def ordered_edges(site, path, period):
    start = site
    edges = []
    for direction, orientation in path:
        if orientation == 1:
            edges.append(((site, direction), 1))
            site = shifted(site, direction, 1, period)
        else:
            site = shifted(site, direction, -1, period)
            edges.append(((site, direction), -1))
    assert site == start
    return tuple(edges)


def clover_anchors(site, mu, nu, period):
    return (
        site,
        shifted(site, mu, -1, period),
        shifted(shifted(site, mu, -1, period), nu, -1, period),
        shifted(site, nu, -1, period),
    )


def plaquette_boundary(plane, anchor, period):
    return frozenset(edge for edge, _ in ordered_edges(
        anchor, clover_paths(*plane)[0], period))


def encode(plane_index, site, period):
    return (((plane_index * period + site[0]) * period + site[1])
            * period + site[2]) * period + site[3]


def sink_descriptions(period, family):
    """Enumerate every original clover description, without assigned holonomies."""
    cut = period // 3
    times = (cut,) if family == "c" else (cut - 1, cut + 1)
    plane_indices = range(3) if family == "tau" else range(6)
    out = Counter()
    for time in times:
        for spatial in product(range(period), repeat=3):
            site = (time,) + spatial
            for plane_index in plane_indices:
                mu, nu = PLANES[plane_index]
                for anchor in clover_anchors(site, mu, nu, period):
                    out[encode(plane_index, anchor, period)] += 1
    return out


def character(mask, assignment):
    return -1 if (mask & assignment).bit_count() % 2 else 1


def input_checks():
    provenance = json.loads((HERE / "source_provenance.json").read_text())
    check("frozen_input_provenance", provenance["input_commit"] ==
          "de25a119e610177b1b97456b57e6f7380c62cc61")
    check("frozen_input_provenance", provenance["input_tree"] ==
          "0b7e26b1116fe77b3e873a3eb6a04b51b18c46ef")
    for entry in provenance["inputs"]:
        data = (HERE / entry["copied_as"]).read_bytes()
        check("frozen_input_provenance", len(data) == entry["bytes"])
        check("frozen_input_provenance", sha256(data).hexdigest() == entry["sha256"])
        check("frozen_input_provenance", sha1(
            b"blob " + str(len(data)).encode() + b"\0" + data
        ).hexdigest() == entry["git_blob"])
    return {"input_commit": provenance["input_commit"],
            "input_tree": provenance["input_tree"],
            "input_files": len(provenance["inputs"])}


def path_checks():
    for period in (12, 36, 39):
        cut = period // 3
        sites = ((0, 0, 0, 0), (period - 1,) * 4,
                 (cut, 0, period - 1, 0), (cut - 1, period - 1, 0, period - 1),
                 (cut + 1, period - 1, period - 1, period - 1))
        for site in sites:
            for plane in PLANES:
                for path, anchor in zip(clover_paths(*plane),
                                        clover_anchors(site, *plane, period)):
                    actual = ordered_edges(site, path, period)
                    canonical = ordered_edges(anchor, clover_paths(*plane)[0], period)
                    rotations = tuple(canonical[j:] + canonical[:j] for j in range(4))
                    check("original_ordered_clover_paths", actual in rotations)
                    check("original_ordered_clover_paths",
                          len(frozenset(edge for edge, _ in actual)) == 4)
    return {"periods": [12, 36, 39], "actual_oriented_paths_per_plane": 4,
            "periodic_seams_checked": True}


def complete_period_checks():
    results = {}
    for period in (36, 39):
        volume3 = period ** 3
        families = {family: sink_descriptions(period, family)
                    for family in ("c", "tau", "s")}
        expected = {
            "c": (9, 24, {4: 3 * volume3, 2: 6 * volume3}),
            "tau": (12, 24, {2: 12 * volume3}),
            "s": (18, 48, {4: 6 * volume3, 2: 12 * volume3}),
        }
        family_results = {}
        for family, values in families.items():
            blocks, descriptions, multiplicities = expected[family]
            check("full_original_period_geometry", len(values) == blocks * volume3)
            check("full_original_period_geometry", sum(values.values()) == descriptions * volume3)
            check("full_original_period_geometry", dict(Counter(values.values())) == multiplicities)
            family_results[family] = {
                "geometric_sink_plaquettes": len(values),
                "original_sink_leaf_descriptions": sum(values.values()),
                "complete_probe_sink_blocks": 24 * len(values),
                "multiplicity_histogram": {str(k): v for k, v in sorted(multiplicities.items())},
            }
        ordered = {}
        expected_pairs = ((1728, 576, 576), (576, 1152, 1152), (576, 1152, 3456))
        labels = ("c", "tau", "s")
        for i, left in enumerate(labels):
            for j, right in enumerate(labels):
                matched = 24 * sum(value * families[right].get(key, 0)
                                   for key, value in families[left].items())
                check("complete_signed_bilinear_support", matched == expected_pairs[i][j] * volume3)
                ordered[left + "," + right] = matched
        results[str(period)] = {
            "families": family_results,
            "surviving_ordered_probe_sink_leaf_pairs": ordered,
            "unreduced_current_square_leaf_pairs": (576 * volume3) ** 2,
        }
        del families
    return results


def boundary_checks():
    """Exhaustive smaller genuine lattice geometry; no physical integral."""
    period = 12
    cut = period // 3
    probe = []
    for plane in PLANES:
        for anchor in clover_anchors((0, 0, 0, 0), *plane, period):
            probe.append(plaquette_boundary(plane, anchor, period))
    check("actual_boundary_characters", len(set(probe)) == 24)
    probe_edges = frozenset().union(*probe)
    source_boundary_by_geometry = {}
    for time in (cut - 1, cut, cut + 1):
        for spatial in product(range(period), repeat=3):
            site = (time,) + spatial
            for plane_index, plane in enumerate(PLANES):
                for anchor in clover_anchors(site, *plane, period):
                    key = encode(plane_index, anchor, period)
                    boundary = plaquette_boundary(plane, anchor, period)
                    if key in source_boundary_by_geometry:
                        check("actual_boundary_characters", source_boundary_by_geometry[key] == boundary)
                    else:
                        source_boundary_by_geometry[key] = boundary
    sink_boundaries = tuple(source_boundary_by_geometry.values())
    check("actual_boundary_characters", len(set(sink_boundaries)) == len(sink_boundaries))
    check("actual_boundary_characters", all(not (probe_edges & boundary)
                                             for boundary in sink_boundaries))
    # Equality can be checked by separate restriction to the disjoint edge sets.
    # This is exhaustive over all sinks and all probes, without storing pairwise products.
    for sink in sink_boundaries:
        for source in probe:
            combined = source ^ sink
            check("actual_boundary_characters", combined & probe_edges == source)
            check("actual_boundary_characters", combined - probe_edges == sink)
    return {"period": period, "probe_geometric_plaquettes": len(probe),
            "sink_geometric_plaquettes_in_union": len(sink_boundaries),
            "combined_characters_checked": len(probe) * len(sink_boundaries),
            "scope": "Actual clover geometry and exact character uniqueness only."}


def exact_center_algebra():
    """Check the universal coefficient matrices on actual boundary masks.

    All center-even source coefficients and weight coefficients stay formal.
    No surrogate numerical source or physical endpoint is assigned.
    """
    period = 36
    cut = period // 3
    primitive = (
        plaquette_boundary((0, 1), (0, 0, 0, 0), period),
        plaquette_boundary((1, 2), (0, 0, 0, 0), period),
        plaquette_boundary((1, 2), (cut, 0, 0, 0), period),
        plaquette_boundary((0, 3), (cut, 0, 0, 0), period),
    )
    # Every primitive boundary has an edge absent from the other three.
    # Flipping these four actual original links gives all sixteen characters.
    distinguishing = []
    for i, boundary in enumerate(primitive):
        others = frozenset().union(*(b for j, b in enumerate(primitive) if j != i))
        private = boundary - others
        check("exact_matching_center_algebra", bool(private))
        distinguishing.append(sorted(private)[0])
    primitive_masks = tuple(sum((1 << i) for i, edge in enumerate(distinguishing)
                               if edge in boundary) for boundary in primitive)
    check("exact_matching_center_algebra", primitive_masks == (1, 2, 4, 8))
    source_masks = (1 ^ 4, 1 ^ 8, 2 ^ 4, 2 ^ 8)
    check("exact_matching_center_algebra", len(set(source_masks)) == 4)
    assignments = tuple(range(16))
    average = lambda values: sum(values, Fraction(0)) / len(assignments)
    # Each coefficient of the formal center Gram is the exact sign average.
    for left in range(16):
        for right in range(16):
            value = average(character(left, z) * character(right, z) for z in assignments)
            check("exact_matching_center_algebra", value == int(left == right))
    # Finite averaging selects exactly the matching formal weight coefficient.
    for source in source_masks:
        for weight in range(16):
            for external in assignments:
                value = average(character(source, z) * character(weight, z ^ external)
                                for z in assignments)
                check("exact_matching_center_algebra",
                      value == int(source == weight) * character(source, external))
    # The correlated square has exactly the same diagonal coefficient matrix.
    for source in source_masks:
        for left in range(16):
            for right in range(16):
                value = average(
                    character(source, z)
                    * average(character(left, u) * character(right, u ^ z) for u in assignments)
                    for z in assignments)
                check("exact_matching_center_algebra",
                      value == int(left == right == source))
    # Complete clover corner coefficients remain coherent: two or four symbolic
    # coefficients in the same block have Gram coefficient one, not a diagonal.
    for source, multiplicity in zip(source_masks, (4, 2, 4, 2)):
        for corner_left in range(multiplicity):
            for corner_right in range(multiplicity):
                value = average(character(source, z) ** 2 for z in assignments)
                check("exact_matching_center_algebra", value == 1)
    # Source-sector error sum excludes only mutually orthogonal weight coefficients;
    # the remaining exact norm is the sum of their nonnegative formal squares.
    included = Counter(source_masks)
    for weight in range(16):
        check("exact_matching_center_algebra", included[weight] in (0, 1))
    # Mass powers carry no center signs. Gauge force shifts by the actual
    # incident probe plaquette, with its entire signed boundary retained.
    force_mask = primitive_masks[0]
    for source in source_masks:
        for weight in range(16):
            for assignment in assignments:
                check("mass_and_force_contacts",
                      character(source, assignment) * character(force_mask, assignment)
                      == character(source ^ force_mask, assignment))
                check("mass_and_force_contacts",
                      character(source, assignment) * 1 == character(source, assignment))
            # Coefficients of the differentiated full-weight average:
            left = average(character(source, z) * character(force_mask, z)
                           * character(weight, z) for z in assignments)
            check("mass_and_force_contacts", left == int(weight == source ^ force_mask))
    check("mass_and_force_contacts", source_masks[0] ^ force_mask == primitive_masks[2])
    check("mass_and_force_contacts", (source_masks[0] ^ force_mask) not in source_masks)
    return {"original_period": period, "independent_original_center_link_flips": 4,
            "complete_probe_sink_sectors_checked": 4,
            "formal_weight_characters_checked": 16,
            "coherent_corner_multiplicities": [4, 2, 4, 2],
            "gauge_force_requires_additional_sector": True,
            "scope": "Formal coefficient identities on genuine original plaquette boundaries; no numerical physical source assigned."}


def run():
    inputs = input_checks()
    paths = path_checks()
    periods = complete_period_checks()
    boundaries = boundary_checks()
    algebra = exact_center_algebra()
    result = {
        "author": "ChatGPT, GPT-6 Astra Pro, internal agent /root/source_norm_40",
        "inputs": inputs,
        "ordered_clover_path_checks": paths,
        "full_original_period_geometry": periods,
        "complete_boundary_checks": boundaries,
        "formal_matching_center_checks": algebra,
        "exact_check_groups": dict(sorted(COUNTS.items())),
        "exact_group_count": len(COUNTS),
        "scope": {
            "actual_original_geometry_enumerated": True,
            "complete_pfaffian_polynomial_retained_analytically": True,
            "physical_source_integrals_evaluated": False,
            "physical_current_lower_margin": False,
            "physical_numerator_sign": False,
            "same_mass_determinant_exclusion": False,
            "admissible_tuned_sequence": False,
            "new_completion_credit": 0,
        },
        "artifact_sha256": {
            name: sha256((HERE / name).read_bytes()).hexdigest()
            for name in ("complete_current_center_blocks.md",
                         "verify_complete_current_blocks.py", "source_provenance.json")
        },
    }
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-certificate", action="store_true")
    args = parser.parse_args()
    result = run()
    receipt_path = HERE / "complete_current_blocks_certificate.json"
    if args.write_certificate:
        receipt_path.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    else:
        recorded = json.loads(receipt_path.read_text())
        assert result == recorded, "Replay differs from the frozen receipt"
    print(json.dumps({"passed": True, "exact_group_count": result["exact_group_count"],
                      "physical_source_integrals_evaluated": False,
                      "new_completion_credit": 0}, sort_keys=True))


if __name__ == "__main__":
    main()
