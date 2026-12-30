"""Compare an existing --out replay against a freshly staged source closure.

This secondary consistency check never loads oleans. A replay with verify.py
is required for proof evidence. SHA256 values identify sources and axiom logs,
not a machine, a compiler cache or a particular file system layout.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import tempfile


ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
NAME = re.compile(r"'([^'\s]+(?:'[\w.]*)*)' (?:does not depend on any axioms|"
                  r"depends on axioms: \[([^\]]+)\])")


def require(ok, why):
    if not ok:
        raise ValueError(why)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def fingerprint(data):
    return sha(json.dumps(data, sort_keys=True, indent=2).encode() + b"\n")


def read_log(text, module, expected, full):
    obs = {}
    for line in re.sub(r"\n[ \t]+", " ", text.removesuffix("\n")).splitlines():
        if line == "Try this: abel_nf" and module == "XuGap.ActualU2GWAlgebra":
            continue
        m = NAME.fullmatch(line)
        require(m, (module, line))
        name, uses = m.groups()
        require(name not in obs, (module, "duplicate", name))
        ax = sorted(uses.split(", ")) if uses else []
        require(set(ax) <= ALLOWED and len(ax) == len(set(ax)), line)
        obs[name] = ax
    pending = set(obs)
    for k in sorted(expected, key=len, reverse=True):
        matches = [a for a in pending if a == k or (not full and a.endswith("." + k))]
        require(len(matches) == 1, (module, k, matches))
        pending.remove(matches[0])
    require(not pending, (module, "unexpected", pending))
    return obs


def compare(out, tmp, v, focused, public):
    graph, names, ext = v["sources"](tmp, False)
    if focused:
        v["focus"](tmp, graph, ext)
    require((out / "focused.json").exists() == focused, "wrong replay mode")
    for manifest in ["donors.json", "mathlib.txt"] + (["focused.json"] if focused else []):
        require((tmp/manifest).read_bytes() == (out/manifest).read_bytes(), manifest)
    local = {v["ENTRY"].split(".")[0] + "." + name for name in v["LOCAL"]}
    catalog, reports, own = {}, {}, {}
    for module in sorted(graph):
        path = Path(*module.split(".")).with_suffix(".lean")
        data = (tmp/path).read_bytes()
        require(data == (out/path).read_bytes(), path)
        catalog[module] = sha(data)
        log = (out/"reports"/(module+".log")).read_text()
        reports[module] = read_log(log, module, names[module], module in local)
        if module in local:
            require(not (own.keys() & reports[module].keys()), module)
            own.update(reports[module])
    totals = {
        "mode": "focused" if focused else "original",
        "modules": len(graph),
        "local_modules": len(local),
        "reports": sum(map(len, reports.values())),
        "local_reports": len(own),
        "sources_sha256": fingerprint(catalog),
        "reports_sha256": fingerprint(reports),
        "local_sources_sha256": fingerprint({k: catalog[k] for k in local}),
        "local_reports_sha256": fingerprint(own),
    }
    if public:
        query = "import " + v["ENTRY"] + "\n" + "".join(
            "#print axioms " + k + "\n" for k in sorted(own))
        require((out/"PublicCheck.lean").read_text() == query, "wrong public import")
        log = (out/"reports"/"PublicCheck.log").read_text()
        require(read_log(log, "PublicCheck", own, True) == own, "public report mismatch")
        totals["public_log_sha256"] = sha(log.encode())
    return totals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--focused", action="store_true")
    parser.add_argument("--modules-only", action="store_true")
    args = parser.parse_args()
    v = runpy.run_path(str(Path(__file__).with_name("verify.py")))
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(compare(args.out, Path(tmp), v, args.focused,
                                 not args.modules_only), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
