"""Compare the two saved small-region replays without loading project objects."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import runpy

C = runpy.run_path(str(Path(__file__).resolve().with_name("region_client.py")))
I = C["inc"]
require, sha = C["require"], C["sha"]
CLIENT = "1bfb31712a8e606094f405c66c326493184832652dc2f32640a93c72545b029d"


def get(root, file, expected=None):
    path = root / file
    if expected is not None:
        require(sha(path) == expected, file)
    return json.loads(path.read_bytes())


def environment(root, note, modules, public):
    audit = root / "audit.jsonl"
    require(sha(audit) == note["audit"], "environment digest")
    totals, names, checks = {}, {}, {}
    for k, (name, ax) in map(json.loads, audit.read_text().splitlines()):
        require(k in modules and k not in totals, k)
        if isinstance(name, int):
            require(0 <= ax <= name and ax == len(names.get(k, {})), k)
            totals[k] = (name, ax)
            continue
        require(name not in names.setdefault(k, {}) and set(ax) <= I["ALLOWED"], name)
        names[k][name] = sorted(ax)
        if name in public:
            require(name not in checks, name)
            checks[name] = (k, sorted(ax))
    require(totals.keys() == modules, "missing module")
    require(sum(x for x, _ in totals.values()) == note["constants"], "constant count")
    require(sum(y for _, y in totals.values()) == note["theorems"], "theorem count")
    require({n: a for n, (_, a) in checks.items()} == public, "printed and imported theorems")
    if "native" in note:
        raw = root / "native.jsonl"
        require(sha(raw) == note["native"], "4.19 inventory")
        safe, theorems = Counter(), {}
        for pos, line in enumerate(raw.read_text().splitlines()):
            k, i, n, tag, deps = json.loads(line)
            require(pos == i and k in modules and set(deps) <= I["ALLOWED"], (k, i))
            if tag in {"theorem", "checked"}:
                safe[k] += 1
            else:
                require(tag in {"unsafe", "unsafe axiom", "partial"} and not deps, (k, n))
            if tag == "theorem":
                require(n not in theorems.setdefault(k, {}), (k, n))
                theorems[k][n] = sorted(deps)
        require(all(safe[k] == totals[k][0] for k in modules) and theorems == names, "4.19 scan")
    return checks


def compare_one(mode, inc, out):
    old, note = get(inc, "verified.json"), get(out, "verified.json")
    version = {"419": "4.19.0", "432": "4.32.0"}[mode]
    require(old["compiler"] == note["compiler"] and "version " + version + "," in note["compiler"], mode)
    require(("native" in note) == (mode == "419"), "native inventory")
    require(old["base"] == I["BASE"][mode], "parent input")
    require(old["inputs"] == note["inputs"] == C["INPUTS"][mode], "increment")
    require(old["public"] == note["parent"] == C["PUBLIC"] and note["client"] == CLIENT, "report digest")
    inputs = get(inc, "inputs.json", old["inputs"])
    reused = get(inc, "reuse.json", old["reuse"])
    require(len(inputs) == 129 and len(reused) == 230 and not inputs.keys() & reused.keys(), "module sets")
    public = get(inc, "public.json", old["public"])
    extra = get(out, "client.json", CLIENT)
    require(len(public) == 2768 and len(extra) == 111 and not extra.keys() & public.keys(), "coverage")
    records = get(out, "records.json", note["records"])
    sources = C["materialize"](C["contracts"]["ROOT"])
    require(records.keys() == sources.keys(), "client list")
    printed = {}
    for k, src in sources.items():
        path, log = out / (k + ".lean"), out / (k + ".log")
        require(src.encode() == path.read_bytes() and sha(path) == records[k]["source"], k)
        require(sha(log) == records[k]["log"], log)
        found = I["reports"](log)
        require(len(found) == records[k]["reports"] and not found.keys() & printed.keys(), k)
        printed.update(found)
    require(printed == extra, "client reports")
    passed = re.findall(r"(?m)^PASS (\S+)$", (out / "Joined.log").read_text())
    expected = ["XuGap.Compose." + p + t for t, _ in C["contracts"]["TARGETS"].values()
                for p in ("gap_of_", "from_")]
    require(len(passed) == note["contracts"] == 10 and sorted(passed) == sorted(expected), "interfaces")
    modules = inputs.keys() | reused.keys() | sources.keys()
    require(len(modules) == note["modules"] == 365 and note["reports"] == 2879, "joint counts")
    return environment(out, note, modules, {**public, **extra})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("inc419", "checked419", "inc432", "checked432"):
        parser.add_argument(key, type=Path)
    a = parser.parse_args()
    first = compare_one("419", a.inc419, a.checked419)
    second = compare_one("432", a.inc432, a.checked432)
    require(first == second, "different theorem origins or axiom sets")
    print(f"PASS {len(first)} public declarations, matching modules and axiom sets, 10 interfaces")
