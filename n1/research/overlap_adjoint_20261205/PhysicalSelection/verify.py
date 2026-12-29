"""Replay the physical sector construction and all its project imports with Lean 4.19.0."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PARENT = HERE.parent / "CommonRing/verify.py"
ENTRY = "PhysicalSelection.FreeSector"
PARENT_SHA = "d2bb292e7182156703fd322f68c9c6b6b1cb6e06769f5845b5b8584b96fde1b8"
PARENT_PLAN = "1b38b5cabd8770719254ad7e2d8613463d6ebe723c9d70fd7d6a86d8c0cbe128"
SUPPLEMENT = "696e36f214236055e85820c013adbdee7a1a0419905e401fda769f05ea9f6142"


def stage(out):
    if hashlib.sha256(PARENT.read_bytes()).hexdigest() != PARENT_SHA:
        raise ValueError("unexpected CommonRing driver")
    common = runpy.run_path(str(PARENT))
    odd = common["parent"](out)
    core = odd["core"]
    check, save, sha, rel = (core[k] for k in ("check", "save", "sha", "rel"))
    tree, records, reports = common["stage"](out, False, odd)
    odd["pinned"](out / "inputs.json", PARENT_PLAN)
    extra = json.loads(odd["pinned"](HERE / "supplement.json", SUPPLEMENT))
    files = {key: ROOT / item["path"] for key, item in extra.items()}
    local = {"PhysicalSelection." + path.stem: path for path in HERE.glob("*.lean")}
    check(not extra.keys() & local.keys(), "overlapping new names")
    files.update(local)
    check(not records.keys() & files.keys(), "overlapping parent names")
    seen = set().union(*reports.values())
    for name, path in sorted(files.items()):
        data = path.read_bytes()
        source = odd["ROOT"] / path.relative_to(ROOT)
        item, names = odd["inspect"](data, name, source, name in local)
        if name in extra:
            check(item == extra[name], f"source changed {name}")
            # Some imported files print short names inside one namespace.
            # Authenticate namespace and declaration count against the source.
            code = data.decode()
            printed = odd["d4"]["PRINT"].findall(code)
            if any("." not in v for v in printed):
                ns = re.findall(r"(?m)^namespace (\S+)", code)
                check(ns in (["XuGap"], ["XuGap.NativeSchwartz"]), f"ambiguous namespace {name}")
                names = {v if "." in v else ns[0] + "." + v for v in printed}
        check(len(names) == item["prints"] and not names & seen, f"repeated report {name}")
        seen.update(names)
        records[name], reports[name] = item, names
        dst = tree / rel(name).with_suffix(".lean")
        dst.parent.mkdir(exist_ok=True, parents=True)
        dst.write_bytes(data)
    required = odd["closure"]([ENTRY], records)
    check(required == records.keys(), f"unreachable modules {sorted(records.keys() - required)}")
    save(out / "inputs.json", records)
    print("PhysicalSelection", len(records), len(seen), sha(out / "inputs.json"), flush=True)
    return odd, tree, records, reports, local


def verify(out, tree, records, reports, local, odd, jobs):
    core, d4 = odd["core"], odd["d4"]
    check, save = core["check"], core["save"]
    original = d4["check_report"]

    def check_report(output, expected, label):
        if label == "XuGap.ActualFarGridScalarLimit":
            check(hashlib.sha256((output + "\n").encode()).hexdigest() ==
                  "815405fe11fefba0f04fce04fc68af751f2c82088ccfcd03720d41ac81c42ec0",
                  "unexpected far grid diagnostic")
            output = output.removeprefix("Try this: ring_nf\n")
        original(output, expected, label)

    d4["check_report"] = check_report
    odd["build"](out, tree, records, reports, jobs, True)
    lean, _, libraries = core["context"](records, out)
    names = set().union(*(reports[key] for key in local))
    path = tree / "SingleImport.lean"
    path.write_text(f"import {ENTRY}\n" + "".join(f"#print axioms {x}\n" for x in sorted(names)))
    output, digest = core["compile_one"](lean, [tree, *libraries], out, tree, "SingleImport", path, tree)
    check_report(output, names, "SingleImport")
    done = json.loads((out / "verified.json").read_bytes())
    done.update(single_import=digest, new_reports=len(names))
    save(out / "single.json", done)
    print("Single import", json.dumps(done, sort_keys=True), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--sources-only", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("invalid jobs")
    out = args.out.resolve()
    out.mkdir()
    odd, tree, records, reports, local = stage(out)
    if not args.sources_only:
        verify(out, tree, records, reports, local, odd, args.jobs)


if __name__ == "__main__":
    main()
