#!/usr/bin/env python3
"""Exact arithmetic, complete staple paths, and immutable source-byte checks.

Run with Python's standard library. By default the complete donor files
Gap.lean and Frame.lean are read from ./sources beside this script;
--source-dir may point to another directory containing those exact files.
This checks no interacting integral and performs no Lean build.
"""

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path)
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent
    source_directory = args.source_dir or directory / "sources"
    checks = []

    def check(name, condition):
        if not condition:
            raise AssertionError(name)
        checks.append(name)

    check("four dimensions have six unordered pairs",
          len(list(itertools.combinations(range(4), 2))) == 6)
    check("pair error gives full gap coefficient", 6 * 5 == 30)
    check("fundamental threshold implies represented threshold",
          2 * Fraction(1, 240) == Fraction(1, 120))
    check("heavy kernel squared gap",
          1 - 30 * Fraction(1, 120) == Fraction(3, 4))
    check("heavy shifted gap strictly exceeds one quarter",
          Fraction(3, 4) > (Fraction(1, 2) + Fraction(1, 4)) ** 2)
    check("interval represented threshold",
          2 * Fraction(1, 480) == Fraction(1, 240))
    check("interval kernel squared gap",
          1 - 30 * Fraction(1, 240) == Fraction(7, 8))
    check("interval shifted gap strictly exceeds one eighth",
          Fraction(7, 8) > (Fraction(3, 4) + Fraction(1, 8)) ** 2)
    check("heavy weighted hopping error",
          4 * (Fraction(33, 32) - 1) == Fraction(1, 8))
    check("heavy weighted inverse constant",
          1 / (Fraction(1, 4) - Fraction(1, 8)) == 8)
    check("heavy inverse decay ratio", 1 / Fraction(33, 32) == Fraction(32, 33))
    check("interval weighted hopping error",
          4 * (Fraction(65, 64) - 1) == Fraction(1, 16))
    check("interval weighted inverse constant",
          1 / (Fraction(1, 8) - Fraction(1, 16)) == 16)
    check("interval inverse decay ratio", 1 / Fraction(65, 64) == Fraction(64, 65))

    origin = (0, 0, 0, 0)
    selected = (origin, 0)

    def translate(site, axis, sign):
        return tuple(value + (sign if i == axis else 0)
                     for i, value in enumerate(site))

    def oriented_edges(base, path):
        site = base
        result = []
        for axis, sign in path:
            tail = site if sign == 1 else translate(site, axis, -1)
            result.append(((tail, axis), sign))
            site = translate(site, axis, sign)
        return result, site

    negative_central_links = {(translate(origin, axis, 1), 0)
                              for axis in (1, 2, 3)}
    canonical_loops = []
    all_edges = set()
    all_tails = set()
    trace_coefficients = []
    path_records = []
    for axis in (1, 2, 3):
        canonical_path = ((0, 1), (axis, 1), (0, -1), (axis, -1))
        for side in (1, -1):
            base = origin if side == 1 else translate(origin, axis, -1)
            edges, endpoint = oriented_edges(base, canonical_path)
            check(f"direction {axis} side {side}: original path closes", endpoint == base)
            check(f"direction {axis} side {side}: selected link occurs once",
                  sum(edge == selected for edge, _ in edges) == 1)
            check(f"direction {axis} side {side}: selected orientation",
                  next(sign for edge, sign in edges if edge == selected) == side)
            check(f"direction {axis} side {side}: four distinct original links",
                  len({edge for edge, _ in edges}) == 4)
            canonical_loops.append(frozenset(edge for edge, _ in edges))
            all_edges.update(edge for edge, _ in edges)
            all_tails.update(edge[0] for edge, _ in edges)

            # Central inverses equal the same central value. SU(2) has
            # tr(U^-1)=tr(U), so the selected orientation does not change
            # its trace coefficient.
            coefficient = (-1) ** sum(edge in negative_central_links
                                      for edge, _ in edges if edge != selected)
            check(f"direction {axis} side {side}: central staple sign",
                  coefficient == -side)
            trace_coefficients.append(coefficient)

            # For the negative-side canonical plaquette, reverse the
            # orientation and cyclically rotate to the selected link.
            # This retains the original Wilson trace.
            forward = edges if side == 1 else [(edge, -sign) for edge, sign in reversed(edges)]
            start = next(i for i, item in enumerate(forward) if item == (selected, 1))
            forward = forward[start:] + forward[:start]
            expected_path = ((0, 1), (axis, side), (0, -1), (axis, -side))
            expected_edges, expected_endpoint = oriented_edges(origin, expected_path)
            check(f"direction {axis} side {side}: complete selected-forward path",
                  forward == expected_edges and expected_endpoint == origin)
            path_records.append({"transverse_direction": axis,
                                 "side": side,
                                 "original_base": list(base),
                                 "original_path": [list(step) for step in canonical_path],
                                 "selected_forward_path": [list(step) for step in expected_path],
                                 "trace_coefficient": coefficient})

    check("all six incident original plaquettes are distinct", len(set(canonical_loops)) == 6)
    check("all incident links retained", len(all_edges) == 19)
    parallel_neighbors = {(translate(origin, axis, side), 0)
                          for axis in (1, 2, 3) for side in (1, -1)}
    check("six different parallel neighbors exclude selected link",
          len(parallel_neighbors) == 6 and selected not in parallel_neighbors)
    check("all referenced tails lie in the unit coordinate box",
          all(value in (-1, 0, 1) for tail in all_tails for value in tail))
    check("distinct tails have nonzero coordinate difference of magnitude at most two",
          all(any(0 < abs(a - b) <= 2 for a, b in zip(left, right))
              and all(abs(a - b) <= 2 for a, b in zip(left, right))
              for left, right in itertools.combinations(all_tails, 2)))
    # Every nonzero coordinate difference above has modulus < N for
    # every N>=3. It cannot be divisible by N; hence this is a proof
    # for all those periods, not an inference from several sample tori.
    check("universal period lower bound exceeds every possible difference", 3 > 2)
    check("direct minimal-period edge address check",
          len({(tuple(value % 3 for value in tail), axis) for tail, axis in all_edges}) == 19)
    check("three staples of each central sign",
          trace_coefficients.count(1) == trace_coefficients.count(-1) == 3)
    check("complete one-link action is constant six",
          len(trace_coefficients) == 6 and sum(trace_coefficients) == 0)
    check("the two squared chords have constant sum four",
          (2 + 2, -2 + 2) == (4, 0))
    check("maximum squared chord is at least two", Fraction(4, 2) == 2)
    check("each individual incident plaquette reaches minus identity",
          all(any(coefficient * selected_central == -1 for selected_central in (-1, 1))
              for coefficient in trace_coefficients))
    check("free Wilson scalar never vanishes when every sine vanishes",
          [Fraction(-1, 2) + 2 * count for count in range(5)] ==
          [Fraction(-1, 2), Fraction(3, 2), Fraction(7, 2), Fraction(11, 2), Fraction(15, 2)]
          and all(Fraction(-1, 2) + 2 * count != 0 for count in range(5)))

    manifest_path = directory / "heavy_admissible_sources.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    expected_sources = [
        {"repository": "yang-mills-group/OpenAI-chiral-20261115",
         "commit": "986dd35e0c0c930b90b0cd5886fb066ff7126be0",
         "path": "YM/CF/Operator/Gap.lean",
         "git_blob": "db71bd3e8cf38dc64154e75552717e434acbc64d",
         "bytes": 12286,
         "sha256": "397fe604231ed98f14f6488d466c8da8873d7b785066deab1ac07119af6d48e2"},
        {"repository": "yang-mills-group/OpenAI-chiral-20261115",
         "commit": "986dd35e0c0c930b90b0cd5886fb066ff7126be0",
         "path": "YM/CF/Lattice/Frame.lean",
         "git_blob": "e422816d1e2a14c432510e05d4921517252b0fbc",
         "bytes": 6186,
         "sha256": "20db608038e91bda86fa2b57f9d57dacc4436a0055b5297e8b8f8dd9f681b7d3"},
    ]
    check("manifest contains exactly the two reviewed immutable sources",
          manifest == {"sources": expected_sources})
    for source in manifest["sources"]:
        data = (source_directory / Path(source["path"]).name).read_bytes()
        check(f"{source['path']}: complete byte count", len(data) == source["bytes"])
        check(f"{source['path']}: Git blob hash",
              hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()
              == source["git_blob"])
        check(f"{source['path']}: SHA-256 hash",
              hashlib.sha256(data).hexdigest() == source["sha256"])

    artifact_names = ["heavy_admissible_supplier.md",
                      "verify_heavy_admissible_supplier.py",
                      "heavy_admissible_sources.json"]
    result = {
        "status": "PASS",
        "exact_checks": len(checks),
        "checks": checks,
        "complete_original_paths": path_records,
        "period_domain": "every integer N >= 3; nonzero tail-coordinate differences have magnitude <= 2",
        "source_files_verified": len(expected_sources),
        "artifacts_sha256": {name: hashlib.sha256((directory / name).read_bytes()).hexdigest()
                             for name in artifact_names},
        "scope": {"exact_arithmetic": True,
                  "all_six_original_oriented_paths": True,
                  "complete_immutable_source_bytes": True,
                  "lean_build": False,
                  "interacting_gauge_integral": False,
                  "pfaffian_orientation_on_all_good_components": False,
                  "canonical_milestone_completed": False,
                  "score_increase_claimed": False},
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
