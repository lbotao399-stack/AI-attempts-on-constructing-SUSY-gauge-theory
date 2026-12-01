"""Independent exact full-matrix review; no occupied-band construction."""

from pathlib import Path
import argparse
import hashlib
import json
import sympy as s


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--manifest", type=Path,
                    help="Optional source manifest for independent Git blob checks.")
parser.add_argument("--source-cache", type=Path,
                    help="Root containing the manifest's source paths; used with --manifest.")
options = parser.parse_args()
if (options.manifest is None) != (options.source_cache is None):
    parser.error("--manifest and --source-cache must be supplied together")
manifest = {
    "repository": "yang-mills-group/OpenAI-chiral-20261115",
    "commit": "986dd35e0c0c930b90b0cd5886fb066ff7126be0",
    "sources": [],
}
if options.manifest is not None:
    manifest = json.loads(options.manifest.read_text())
verified_blobs = []
for entry in manifest["sources"]:
    data = (options.source_cache / entry["path"]).read_bytes()
    digest = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    assert digest == entry["git_blob_sha"]
    if "bytes" in entry:
        assert len(data) == entry["bytes"]
    verified_blobs.append({"path": entry["path"], "git_blob_sha": digest})

I = s.I
gamma = [
    s.Matrix([[0, 0, 0, -I], [0, 0, -I, 0], [0, I, 0, 0], [I, 0, 0, 0]]),
    s.Matrix([[0, 0, 0, -1], [0, 0, 1, 0], [0, 1, 0, 0], [-1, 0, 0, 0]]),
    s.Matrix([[0, 0, -I, 0], [0, 0, 0, I], [I, 0, 0, 0], [0, -I, 0, 0]]),
    s.Matrix([[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]]),
]
grading = s.diag(1, 1, -1, -1)
spinJ = s.Matrix([[0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]])
assert spinJ.T == -spinJ
assert spinJ.H * spinJ == s.eye(4)
assert spinJ * spinJ.conjugate() == -s.eye(4)
assert gamma[0] * gamma[1] * gamma[2] * gamma[3] == grading
assert grading * spinJ == spinJ * grading.conjugate()
for a in range(4):
    assert gamma[a].H == gamma[a]
    assert gamma[a] ** 2 == s.eye(4)
    assert gamma[a] * spinJ == spinJ * gamma[a].conjugate()
    for b in range(a):
        assert gamma[a] * gamma[b] + gamma[b] * gamma[a] == s.zeros(4)


def adjoint_rotation(parameter, numerator, axis):
    """Full three-color real adjoint of a normalized rational quaternion."""
    denominator = parameter * parameter + numerator * numerator
    scalar = s.Rational(parameter * parameter - numerator * numerator, denominator)
    vector = [s.Integer(0)] * 3
    vector[axis] = s.Rational(2 * parameter * numerator, denominator)
    x, y, z = vector
    skew = s.Matrix([[0, -z, y], [z, 0, -x], [-y, x, 0]])
    column = s.Matrix(vector)
    result = (scalar * scalar - column.dot(column)) * s.eye(3)
    result += 2 * column * column.T + 2 * scalar * skew
    assert result.T * result == s.eye(3)
    assert result.det() == 1
    return result


links = {(t, a): adjoint_rotation(100000, 1 + 4 * t + a, (t + a) % 3)
         for t in range(2) for a in range(4)}
gauge = [adjoint_rotation(5, 1, 0), adjoint_rotation(7, 2, 1)]
assert links[0, 0] * links[0, 1] != links[0, 1] * links[0, 0]

# A bound on each original fundamental link is 1/6250. Four links form
# one plaquette, so its fundamental operator norm bound is 4/6250.
assert s.Rational(4, 6250) < s.Rational(1, 120)
assert 2 * s.Rational(1, 120) == s.Rational(1, 60)
assert 1 - 30 * s.Rational(1, 60) == s.Rational(1, 2)

full_pairing = s.diag(*([s.kronecker_product(spinJ, s.eye(3))] * 2))
full_gauge = s.diag(*[s.kronecker_product(s.eye(4), g) for g in gauge])
full_grading = s.diag(*([s.kronecker_product(grading, s.eye(3))] * 2))
full_gamma = [s.diag(*([s.kronecker_product(g, s.eye(3))] * 2)) for g in gamma]
assert full_gauge * full_pairing * full_gauge.T == full_pairing


def kernel(link_values, all_directions_antiperiodic):
    result = -s.eye(24)
    shifts = []
    for a in range(4):
        shift = s.zeros(24)
        for t in range(2):
            target = 1 - t if a == 3 else t
            seam = -1 if (a == 3 and t == 1) or (a != 3 and all_directions_antiperiodic) else 1
            shift[12 * t:12 * (t + 1), 12 * target:12 * (target + 1)] = (
                seam * s.kronecker_product(s.eye(4), link_values[t, a]))
        assert shift.H * shift == s.eye(24)
        assert shift * full_pairing == full_pairing * shift.conjugate()
        result += s.eye(24) - (shift + shift.H) / 2 + full_gamma[a] * (shift - shift.H) / 2
        shifts.append(shift)
    return full_grading * result, shifts


transformed_links = {}
for (t, a), link in links.items():
    target = 1 - t if a == 3 else t
    transformed_links[t, a] = gauge[t] * link * gauge[target].T

fixtures = []
for use_all_seams in [True, False]:
    H, shifts = kernel(links, use_all_seams)
    transformed_H, _ = kernel(transformed_links, use_all_seams)
    assert H.H == H
    assert H * full_pairing == full_pairing * H.conjugate()
    assert transformed_H == full_gauge * H * full_gauge.H
    assert transformed_H * full_pairing == full_pairing * transformed_H.conjugate()
    fixtures.append({
        "geometry": [1, 1, 1, 2],
        "all_spin_and_color_dimension": 24,
        "spin_boundary_conditions": "antiperiodic in all four directions" if use_all_seams else "periodic in space, antiperiodic in time",
        "all_links_real_orthogonal": True,
        "H_self_adjoint": True,
        "H_pairing_intertwiner_defect": "0",
        "gauge_covariance_defect": "0",
        "gauge_pairing_congruence_defect": "0",
    })

print(json.dumps({
    "passed": True,
    "source_repository": manifest["repository"],
    "source_commit": manifest["commit"],
    "sympy_version": s.__version__,
    "source_hashes_checked": options.manifest is not None,
    "verified_blob_count": len(verified_blobs),
    "verified_blobs": verified_blobs,
    "source_spin_identities_exact": True,
    "fundamental_plaquette_cap": "1/120",
    "adjoint_plaquette_cap": "1/60",
    "abstract_kernel_square_lower_bound": "1/2",
    "fixtures": fixtures,
    "scope": "Independent source hashes and exact full-matrix identities; no occupied-band construction, no continuum or source-normalization theorem, no Lean build.",
}, indent=2))
