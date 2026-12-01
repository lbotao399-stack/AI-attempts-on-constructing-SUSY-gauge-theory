#!/usr/bin/env python3
"""Check source identity and the finite reflection-phase algebra.

This is not a Lean build and does not certify continuum bounds.
Use --source-root with a checkout/cache at the pinned upstream commit.
Without it, fetch each pinned raw GitHub file using the standard library.
"""

import argparse
import hashlib
import json
from pathlib import Path
import urllib.request


def git_blob_sha(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()


def exact_complex_multiply(left, right):
    return (
        left[0] * right[0] - left[1] * right[1],
        left[0] * right[1] + left[1] * right[0],
    )


def phase_checks():
    # Source Reflect.chord: false -> 1, true -> i.
    chord = {False: (1, 0), True: (0, 1)}
    count = 0
    for first in (False, True):
        for second in (False, True):
            sign = (-1 if first and second else 1, 0)
            actual = exact_complex_multiply(
                exact_complex_multiply(chord[second], chord[first]), sign
            )
            assert actual == chord[first != second]
            count += 1
    # A diagnostic negative control: deleting the odd phase must fail.
    assert exact_complex_multiply((1, 0), (-1, 0)) != chord[False]
    return count


def geometry_checks():
    # Linear polynomials in the source variables (e, Z.ell, Z.B.val).
    # Exact coefficient arithmetic, not sampled floating point values.
    stepgap = (0, 1, 4)
    addgap = tuple(2 * coefficient for coefficient in stepgap)
    width_pair = tuple(a + 2 * b for a, b in zip((2, 0, 0), stepgap))
    threshold = tuple(a + b for a, b in zip(width_pair, addgap))
    exponent_side = tuple(2 * coefficient for coefficient in threshold)
    assert threshold == (2, 4, 16)
    assert exponent_side == (4, 8, 32)
    return 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root", type=Path)
    args = parser.parse_args()
    base = Path(__file__).resolve().parent
    manifest = json.loads((base / "source_manifest.json").read_text(encoding="utf-8"))
    markers_checked = 0
    for entry in manifest["files"]:
        if args.source_root is not None:
            data = (args.source_root / entry["path"]).read_bytes()
        else:
            url = (
                "https://raw.githubusercontent.com/"
                + manifest["repository"]
                + "/"
                + manifest["commit"]
                + "/"
                + entry["path"]
            )
            with urllib.request.urlopen(url, timeout=30) as response:
                data = response.read()
        actual = git_blob_sha(data)
        if actual != entry["blob_sha"]:
            raise AssertionError(f"Git blob mismatch: {entry['path']}: {actual}")
        # Make sure this check would reject changed source bytes.
        assert git_blob_sha(data + b"\n") != entry["blob_sha"]
        lines = data.decode("utf-8").splitlines()
        for selected in entry["ranges"]:
            assert 1 <= selected["start"] <= selected["end"] <= len(lines)
            excerpt = "\n".join(lines[selected["start"] - 1 : selected["end"]])
            for marker in selected["markers"]:
                assert marker in excerpt, (entry["path"], selected, marker)
                markers_checked += 1
    print(json.dumps({
        "source_repository": manifest["repository"],
        "source_commit": manifest["commit"],
        "source_blobs_verified": len(manifest["files"]),
        "declaration_markers_verified": markers_checked,
        "reflection_phase_cases_verified": phase_checks(),
        "omitted_odd_phase_negative_control": "rejected",
        "geometry_coefficient_identities_verified": geometry_checks(),
        "source_mutation_negative_controls": len(manifest["files"]),
        "lean_compilation": "not run",
        "physical_majorana_hypotheses": "not certified by this program",
    }, indent=2))


if __name__ == "__main__":
    main()
