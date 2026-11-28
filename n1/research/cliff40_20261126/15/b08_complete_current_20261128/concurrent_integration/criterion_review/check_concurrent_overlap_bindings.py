#!/usr/bin/env python3
"""Read-only provenance and exact arithmetic for the additive scope review."""

from fractions import Fraction
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
OLD_COMMIT = "a539cdbd386742764ec36ba1e963eb8bededdca7"
NEW_COMMIT = "899195dfc5db0604bcdcc30679b64127c5f8117d"
OLD_TREE = "b35ef6f10718326a06236506beaf14146032525e"
NEW_TREE = "2592bd435122486c55cc6926c515d28c5814c96e"
PREFIX = "n1/research/cliff40_20261126/15/b08_complete_current_energy_20261128/"
FILES = [
    "README.md",
    "acceptance/final_acceptance_audit.md",
    "complete_current_transport_limit.md",
    "current/complete_adjoint_bilinear_and_score.md",
    "current/local_haar_current_transport.md",
    "acceptance/complete_current_curvature_bound.md",
]
FROZEN_INPUTS = {
    "target4050-implementation/concurrent_supplier_overlap.md":
        "5a319928dba15812d5780f29a745529c621ddf89cde124c9511918471612a2d6",
    "target4050-implementation/concurrent_supplier_overlap_receipt.json":
        "0c0234b13ce285557d2c9ccf7be54457ac85be0069111c4522e47bec8d6017ac",
    "target4050-scope/proposed_current_supplier_refinement.json":
        "5451b242455aaabb6ce2278a15c2073754656f4fc0e49ee70558b3b4820c37c8",
    "target4050-differential/scoring_review/distinct_current_supplier_criterion_review.md":
        "f2eb952026d5f94ec4acf919242769fb2a362530e923d6f42dd61589bba1302d",
    "target4050-differential/scoring_review/distinct_current_supplier_criterion_review_receipt.json":
        "9237db6ba0cec2c482a4ca7c714c572260a1a15797721bf4cd94471d2829352a",
    "target4050-propagation/actual_current_logarithmic_normalization.md":
        "1fec807efe643cbd79644f564f2e6354aa1089f536d3b9082c19aa7e597f38cc",
}


def fingerprint(path):
    data = path.read_bytes()
    return {
        "path": str(path.relative_to(ROOT)),
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob_sha": hashlib.sha1(
            b"blob " + str(len(data)).encode() + b"\0" + data
        ).hexdigest(),
    }


old = json.loads((ROOT / "admissibility_delivery_tree_binding.json").read_text())
new = json.loads((ROOT / "target4050_concurrent_tree_binding.json").read_text())
assert old["commit"] == OLD_COMMIT and old["tree"]["sha"] == OLD_TREE
assert new["commit"] == NEW_COMMIT and new["tree"]["sha"] == NEW_TREE
assert old["tree"]["truncated"] is False and new["tree"]["truncated"] is False
old_blobs = {x["path"]: x["sha"] for x in old["tree"]["tree"] if x["type"] == "blob"}
new_blobs = {x["path"]: x["sha"] for x in new["tree"]["tree"] if x["type"] == "blob"}
concurrent = []
for relative in FILES:
    item = fingerprint(ROOT / "susy-live" / (PREFIX + relative))
    assert item["git_blob_sha"] == new_blobs[PREFIX + relative]
    item["source_commit"] = NEW_COMMIT
    item["repository_path"] = PREFIX + relative
    concurrent.append(item)
canonical = [
    path for path in old_blobs
    if path.startswith("n1/milestones/") or path == "coordination/assessment.json"
]
assert canonical
assert all(new_blobs[path] == old_blobs[path] for path in canonical)
assert not any(
    (path.startswith("n1/milestones/") or path == "coordination/assessment.json")
    and path not in old_blobs
    for path in new_blobs
)
frozen = []
for path, expected in FROZEN_INPUTS.items():
    item = fingerprint(ROOT / path)
    assert item["sha256"] == expected
    frozen.append(item)

# The accepted canonical scale is bounded by exp(36 N^3).
# m+7<8 and exp(3)>1+3+9/2>8 justify log(m+7)<3 exactly.
assert Fraction(1) + 3 + Fraction(9, 2) > 8
assert 18 + 6 * 3 == 36
assert 36 + 200 + 2000 == 2236
assert 4 * 2236 == 8944 and 4 * 64 == 256
# Polynomial identity: 4(N/3-4)-(N-4)=(N-36)/3>=0.
assert (4 * Fraction(1, 3) - 1, 4 * (-4) + 4) == (Fraction(1, 3), -12)
assert Fraction(1, 3) * 36 - 12 == 0
assert Fraction(2021, 50) + Fraction(1, 50) == Fraction(1011, 25)
assert sum(map(Fraction, [1, 1, 4, 4, 8, 2])) / 100 == Fraction(1, 5)

result = {
    "reviewer": "ChatGPT, GPT-6 Astra Pro /root/full_differential_4050",
    "task": "cliff40-15 / Issue149",
    "all_passed": True,
    "scientific_baseline_commit": OLD_COMMIT,
    "scientific_baseline_tree": OLD_TREE,
    "concurrent_publication_commit": NEW_COMMIT,
    "concurrent_publication_tree": NEW_TREE,
    "concurrent_sources": concurrent,
    "unchanged_canonical_paths_count": len(canonical),
    "unchanged_canonical_paths": canonical,
    "frozen_proposal_and_reviews": frozen,
    "checked_constants": {
        "canonical_scale_exponent": 36,
        "negative_moment_ratio_exponent": 2236,
        "normalization_bracket_constant": 8944,
        "normalization_bracket_log_beta_coefficient": 256,
        "maximum_arc_ratio": 4,
    },
    "counting": {
        "new_primary_scientific_groups": 0,
        "replayed_concurrent_scientific_groups": 0,
        "additional_score": "0",
        "same_single_supplier_credit_if_adopted": "1/50",
        "candidate_score": "1011/25",
    },
    "canonical_writes": 0,
    "frozen_report_writes": 0,
}
output = HERE / "concurrent_overlap_binding_checks.json"
output.write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({
    "all_passed": True,
    "concurrent_blob_matches": len(concurrent),
    "unchanged_canonical_paths": len(canonical),
    "new_primary_scientific_groups": 0,
    "output": str(output),
}))
