"""Offline stage inventory for the pinned October YM committee replay."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

from ym_replay_receipt import CONTROLS, TARGETS, verify

INTEGRITY = "09cd3d3c47072a9b63d61ad3a69ece2d01e581a3a846293ab45bc363dcc58b54"
PROGRESS = "aae4e368c7daa861c884c0fbb146b81da9be02c62ac3ba06bfe72f24a64c5f1a"
INPUTS = {
    "provenance/package-files.json": "dbfae791e08c90190d1e4d9f26ffb15ac6729ebe78ca59abaf72c4a51935b861",
    "provenance/review-imports.json": "f1045a64c01149afb0c0c9d97714ded36e725373ce0f127a3e477e0584860507",
    "provenance/october-import.json": "1ee2d290dfa6786ccd7888a4db7be48cbb55aad72a53e2533b2e1834b2ff1bb8",
}
SUBMISSION_MANIFEST = "7b4aefb2b7554495342c87ae9123e3e4137d02f0c03a08ed3eefe5988f4d9329"
DEPENDENCIES = {
    "plausible": "e12c1910fe855cbfc38803cd4e55543906d5fa62",
    "LeanSearchClient": "c5d5b8fe6e5158def25cd28eb94e4141ad97c843",
    "importGraph": "7e9612bf0b9ee66db3cb5b9988a35afc706f5a12",
    "proofwidgets": "6e311e2a844da9b2cc3971187df2fe0066947b93",
    "aesop": "a7dbf0c63b694e47f425f3dcddbc0e178bb432d3",
    "Qq": "38d591e778f100aec9762bb582f9c7f55f50e9dc",
    "batteries": "023ce7d62a0531e22a5331e20b587817a80d49ff",
    "Cli": "88679d088c9720c27ebdf2ba4dafe17341747f94",
    "mathlib": "81a5d257c8e410db227a6665ed08f64fea08e997",
}
LOGS = {
    "source_build": ("dependency-cache.log", "submission-build.log"),
    "review_and_axioms": ("review-<module>.log (43 records)",),
    "tool_builds": ("build-comparator.log", "build-lean4export.log"),
    "controls": tuple(f"control-{name}.log" for name in CONTROLS),
    **{f"comparator_{name}": (f"comparator-{name}.log",) for name in TARGETS},
    "closing_integrity": ("result.json",),
}
SAFE = re.compile(r"[A-Za-z0-9_.-]+[.]log")
SHA = re.compile(r"[0-9a-f]{64}")


def path_bytes(root, name):
    if name != "result.json" and not SAFE.fullmatch(name):
        raise ValueError(f"invalid relative log location: {name!r}")
    path = root / name
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"missing/linked evidence file: {name}")
    return path.read_bytes()


def status_map(snapshot, inventory=None):
    raw = snapshot.read_bytes()
    digest = sha256(raw).hexdigest()
    r = json.loads(raw)
    out = {"snapshot_sha256": digest, "final_replay": "not_evidenced",
           "gates": {k: {"status": "not_evidenced", "required_locations": v}
                     for k, v in LOGS.items()}}
    if digest == INTEGRITY:
        out.update(snapshot_type="pinned_standalone_integrity", os_correspondence="text_only",
                   submissions=r["integrity_before"]["submission_files"], review_sources=r["integrity_before"]["review_modules"])
        return out
    if digest == PROGRESS:
        out.update(snapshot_type="pinned_running_observation", observed_at=r["observed_at_utc"],
                   modules=r["fresh_completed_project_modules"], source_errors=r["error_lines"])
        out["gates"]["source_build"]["status"] = "running_at_observation"
        return out
    if inventory is None:
        out["snapshot_type"] = "unbound"
        return out
    if snapshot.name != "result.json":
        raise ValueError("the owner inventory must accompany original result.json basename")
    if r.get("input_manifest_hashes") != INPUTS:
        raise ValueError("mismatching pinned committee input manifests")
    if r.get("stage") != "all" or r.get("status") != "passed":
        raise ValueError("no final evidence: requires all/passed")
    if any(r.get(gate, {}).get("submission_manifest_sha256") != SUBMISSION_MANIFEST
           for gate in ("integrity_before", "integrity_after")):
        raise ValueError("wrong source SOURCES.sha256 digest")
    dep = r.get("dependencies", {})
    # Matches verify.py's dependency_pins; Comparator's own compiler differs
    # and cannot be substituted for the original submission toolchain.
    if not re.search(r"\bversion 4[.]32[.]0,", dep.get("lean", "")):
        raise ValueError("wrong original submission Lean toolchain")
    packages = dep.get("packages", [])
    if (len(packages) != len(DEPENDENCIES) or
            {p["name"]: p["revision"] for p in packages} != DEPENDENCIES
            or any(p.get("tracked_changes") is not False for p in packages)):
        raise ValueError("unbound pinned submission dependencies")
    root = snapshot.resolve().parent
    if snapshot.is_symlink():
        raise ValueError("linked result.json")
    expected = dict(inventory)
    if expected.get("result.json") != digest:
        raise ValueError("not bound to independently supplied inventory result digest")
    # All recorded commands, not just endpoints, must have their actual log
    # under the same original run directory. Extra inventory entries do not pass gates.
    names = [c["log"] for c in r["commands"]]
    if len(names) != len(set(names)) or any(n == "result.json" for n in names):
        raise ValueError("duplicate or invalid command log identity")
    for name in names:
        is_sha = isinstance(expected.get(name), str) and SHA.fullmatch(expected[name])
        if not is_sha or sha256(path_bytes(root, name)).hexdigest() != expected[name]:
            raise ValueError(f"missing or wrong independent digest: {name}")
    commands = {c["log"]: c for c in r["commands"]}
    for name in LOGS["tool_builds"]:
        if name not in commands:
            raise ValueError(f"missing tool build log: {name}")
        c = commands[name]
        tool = name.removeprefix("build-").removesuffix(".log")
        if (c.get("name") != "build-" + tool or type(c.get("exit_code")) is not int
                or c["exit_code"] != 0 or c.get("expected_behavior") is not True
                or not c.get("finished_utc") or c["command"][-2:] != ["build", tool]):
            raise ValueError(f"tool build record not successful: {name}")
    verify(root)
    for key, gate in out["gates"].items():
        paths = [n for n in names if n.startswith("review-")] if key == "review_and_axioms" else LOGS[key]
        gate.update(status="bound_structural_match", logs_sha256={n: expected[n] for n in paths})
    out.update(snapshot_type="final_candidate", final_replay="bound_structural_match_only")
    return out


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("receipt", type=Path)
    ap.add_argument("--owner-inventory", type=Path,
                    help="Independently obtained JSON mapping relative filenames to SHA256")
    args = ap.parse_args()
    try:
        inventory = json.loads(args.owner_inventory.read_text()) if args.owner_inventory else None
        out = status_map(args.receipt, inventory)
    except (KeyError, OSError, TypeError, ValueError) as exc:
        ap.exit(1, f"REJECT: {exc}\n")
    print(json.dumps(out, indent=2))
