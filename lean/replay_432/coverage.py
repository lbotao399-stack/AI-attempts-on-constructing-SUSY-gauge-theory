"""Check saved replay receipts and count each tracked Lean file once."""

from __future__ import annotations

import argparse
import collections
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
API = runpy.run_path(str(HERE / "replay.py"))
sha, pin, require = API["sha"], API["pin"], API["require"]


def load(path):
    return json.loads(path.read_bytes())


def rows(path):
    with path.open(encoding="utf-8") as stream:
        for line in stream:
            yield json.loads(line)


def ward(root, report, raw, modules):
    proofs = root / "generated/proofs"
    require(sha(proofs / "inputs.json") == report["inputs"] ==
            "a7a552bd97cd3dea41f7037a0985257fbb100ac9aaad400e9d082f6ae5524762", "Ward inputs")
    require(sha(proofs / "records.jsonl") == report["records"], "Ward records")
    inputs = load(proofs / "inputs.json")
    records = {}
    for name, value in rows(proofs / "records.jsonl"):
        require(name not in records and inputs[name]["sha256"] == value["lean"], name)
        require(set(inputs[name]["imports"]).intersection(inputs) <= records.keys(), name)
        records[name] = value
    require(len(records) == len(inputs) == report["modules"] == 6091, "Ward modules")
    require(sum(r["reports"] for r in records.values()) == report["reports"] == 21158, "Ward reports")
    text = "".join(f"{k} {r['lean']} {r['log']} {r['reports']}\n" for k, r in sorted(records.items()))
    require(API["digest"](text.encode()) == report["audit"], "Ward digest")
    repeated = {k for k, r in records.items() if k in modules and r["lean"] == raw[modules[k]]}
    require(len(repeated) == 8, "Ward templates")
    return len(records) - len(repeated)


def group(scope, root, report, modules, snapshot, edits):
    for key, file in [("inputs", "inputs.json"), ("records", "records.jsonl"), ("audit", "audit.jsonl")]:
        require(sha(root / file) == report[key], file)
    inputs = load(root / "inputs.json")
    repo = API["select"](scope, modules)
    expected = {}
    for k in repo:
        data = (API["ROOT"] / modules[k]).read_text(encoding="utf-8")
        code = API["apply_edits"](k, data, edits)
        expected[k] = API["digest"](code.encode())
        require(expected[k] == inputs[k][0], k)
    name = snapshot if scope == "xu" else scope
    require(pin(expected) == API["STAGED"][name], "wrong source group")
    imported = {k: item[0] for k, item in inputs.items()}
    require(pin(imported)[1] == report["imported_sources"], "imported source digest")
    donor = {k: h for k, h in imported.items() if k.startswith("YM.")}
    if scope in API["DONORS"]:
        require(pin(donor) == API["DONORS"][scope], "external sources")
    else:
        require(not donor, "unexpected external sources")
    generated = {"OctoberSU2Lie"} if scope == "october" else set()
    if generated:
        require(imported["OctoberSU2Lie"] ==
                "8349ed84afd200401b13aa9f7001b8b575c7830d99414adadb435c7464ff7605", "Lie projection")
    require(set(inputs) == set(repo) | set(donor) | generated, "module inventory")
    require((report["project"], report["donor"], report["generated"]) ==
            (len(repo), len(donor), len(generated)), "module counts")
    built = {}
    for row in rows(root / "records.jsonl"):
        k = row["module"]
        require(k not in built and inputs[k][0] == row["source"], k)
        require(set(inputs[k][1]) <= built.keys(), f"{k} precedes a dependency")
        built[k] = row
    require(set(built) == set(inputs) and len(built) == report["modules"], "partial build")
    for key in ("warnings", "reports"):
        require(sum(r[key] for r in built.values()) == report[key], key)
    totals = {}
    declarations = collections.defaultdict(dict)
    for k, (a, b) in rows(root / "audit.jsonl"):
        require(k in built and k not in totals, k)
        if isinstance(a, int):
            require(a >= b == len(declarations[k]), k)
            totals[k] = a, b
        else:
            require(a not in declarations[k], a)
            require(set(b) <= {"propext", "Classical.choice", "Quot.sound"}, a)
            declarations[k][a] = sorted(b)
    require(totals.keys() == built.keys(), "partial audit")
    for i, key in enumerate(("constants", "theorems")):
        require(sum(row[i] for row in totals.values()) == report[key], key)
        require(sum(totals[k][i] for k in repo) == report["repo_" + key], "project " + key)
    if scope == "xu":
        count = API["public_reports"]({k: API["ROOT"] / modules[k] for k in repo}, declarations)
        require(count == report["public_xu"] == report["reports"], "public exports")
    return {k: (totals[k], declarations[k]) for k in repo}


def summarize(roots):
    raw, modules, stamp = API["inventory"]()
    snapshot = API["SNAPSHOTS"][stamp]
    seen = {}
    for scope in API["SCOPES"]:
        hits = [r / scope for r in roots if (r / scope / "verified.json").is_file()]
        require(len(hits) == 1, f"expected one complete {scope} result")
        root = hits[0]
        report = load(root / "verified.json")
        require(report["raw_sources"] == stamp[1] and report["snapshot"] == snapshot, "mixed snapshots")
        require(API["COMPILER"] in report["compiler"], "compiler")
        for key, file in [("edits", "edits.jsonl"), ("script", "replay.py"), ("scanner", "Audit.in")]:
            require(report[key] == sha(HERE / file), file)
        if scope == "ward":
            extra = ward(root, report, raw, modules)
            continue
        for k, value in group(scope, root, report, modules, snapshot, API["adaptations"]()).items():
            require(k not in seen or seen[k] == value, f"overlap mismatch in {k}")
            seen[k] = value
    require(seen.keys() == modules.keys(), "incomplete repository coverage")
    return dict(snapshot=snapshot, source_files=len(seen),
                constants=sum(row[0][0] for row in seen.values()),
                theorems_including_generated=sum(row[0][1] for row in seen.values()),
                extra_ward_sources=extra)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("roots", nargs="+", type=Path, help="output directories from replay.py")
    print(json.dumps(summarize(parser.parse_args().roots), sort_keys=True))
