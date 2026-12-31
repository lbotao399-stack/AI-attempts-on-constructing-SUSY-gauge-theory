"""Recount declarations and audit a retained verify.py output without importing the builder."""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

SOURCE = Path(__file__).resolve().parent
EXPECTED = "e2fc0ab16c992b4d50dd45cfa256673e3557dbbdecfb4f5e3620575f3c85dea9"
DRIVER = "de3e86e8066827f975ef954e37d93733abe835a2d3fb764de5fcabd5bf446c3f"
ROSTER = "d8a5023d8308aa2ce3a1f748658515ad4dacda565645aceacfd9ace9831e458e"
HISTORY = "3eff9b49f71c7342e4506a3a77fe5f5326bd45fb"
REPORTS = "56eccd663f0a00b08992dc0e664869a296460c222b09728eeb89a92960817f06"
BINARY = "ba008bf4aee614ece31e062bfb5e99be87d1967f826c266fe0723dd8b7ac7698"
KINDS = Counter(theorem=593, abbrev=1, structure=4, **{"def": 159})
ALLOWED = {"Classical.choice", "Quot.sound", "propext"}


def require(ok, reason):
    if not ok:
        raise SystemExit(f"FAIL {reason}")


def file_id(path):
    return sha256(path.read_bytes()).hexdigest()


def members(staged):
    index = staged / "manifest.json"
    require(file_id(index) == EXPECTED, "manifest mismatch")
    meta = json.loads(index.read_text())
    graph = meta["graph"]
    reach = set()
    todo = ["BoundaryWords.Result"]
    while todo:
        key = todo.pop()
        if key not in reach:
            reach.add(key)
            todo.extend(graph[key])
    require(len(reach) == 3097 and reach == graph.keys() == meta["sources"].keys(),
            "source closure")
    counts = Counter()
    groups, roots = {}, {}
    for key in sorted(reach):
        path = staged.joinpath(*key.split(".")).with_suffix(".lean")
        data = meta["sources"][key]
        require(file_id(path) == data[-1], f"wrong staged source {key}")
        obj = path.with_suffix(".olean")
        require(obj.is_file() and obj.stat().st_size > 0, f"missing object {key}")
        if not key.startswith("BoundaryWords."):
            continue
        prefix = key.split(".")[0]
        require(data[0] == path.name and file_id(SOURCE / data[0]) == data[-1], key)
        expected = []
        lines = path.read_text().splitlines()
        for line in lines:
            words = line.split()
            if line and line[0].isalpha() and words[0] in KINDS:
                counts[words[0]] += 1
                expected.append(prefix + "." + words[1])
                require(expected[-1] not in roots, expected[-1])
                roots[expected[-1]] = f"{key} {words[0]} {expected[-1]}"
        questions = [s.split()[-1] for s in lines if s.startswith("#print axioms ")]
        require(expected and expected == questions == meta["queries"][key],
                f"declaration inventory {key}")
        groups[key] = expected
    require(set(SOURCE.rglob("*.lean")) ==
            {SOURCE / meta["sources"][name][0] for name in groups}, "local files")
    require(len(groups) == 200 and counts == KINDS, f"inventory {counts}")
    require(groups == meta["queries"], "coverage")
    print(f"{len(reach)} source files and objects, {sum(map(len, graph.values()))} imports")
    print(f"{len(groups)} local modules, {sum(counts.values())} items {dict(counts)}")
    used = (staged / "reused.txt").read_text().splitlines()
    historical = sorted(n for n in reach if meta["sources"][n][0] == HISTORY)
    require(len(historical) == 2107, "historical modules")
    require(used in ([], historical, sorted(reach - groups.keys())), "incomplete reuse list")
    print(f"{len(used)} staged inputs")
    roster = staged / "roots.txt"
    require(file_id(roster) == ROSTER and roster.read_text().splitlines() ==
            [roots[n] for n in sorted(roots)], "root roster")
    return groups


def readings(staged, key, names):
    data = (staged / "reports" / f"{key}.log").read_text()
    blocks = re.split(r"(?=^'BoundaryWords\.)", data, flags=re.MULTILINE)
    out = {}
    for block in blocks:
        if not block.strip():
            continue
        head, body = block.strip()[1:].split("' ", 1)
        require(head not in out and head in names, f"unexpected name {key} {head}")
        if body == "does not depend on any axioms":
            out[head] = []
        else:
            require(body.startswith("depends on axioms: [") and body.endswith("]"), head)
            row = [s.strip() for s in body.partition("[")[2][:-1].split(",")]
            require(len(row) == len(set(row)) and set(row) <= ALLOWED, f"{head} {row}")
            out[head] = sorted(row)
    require(len(out) == len(names) and out.keys() == set(names), f"missing report {key}")
    return out


def binary_id(staged):
    chain = sha256()
    names = sorted(json.loads((staged / "manifest.json").read_text())["sources"])
    for key in names + ["PublicCheck"]:
        obj = staged.joinpath(*key.split(".")).with_suffix(".olean")
        chain.update(f"{key} {file_id(obj)}\n".encode())
    return chain.hexdigest()


def audit(staged):
    groups = members(staged)
    individual = {}
    for key, names in groups.items():
        row = readings(staged, key, names)
        require(not (individual.keys() & row.keys()), f"duplicate in {key}")
        individual.update(row)
    public = staged / "PublicCheck.lean"
    require(public.with_suffix(".olean").stat().st_size > 0, "joint object")
    expected = ["import BoundaryWords.Result", ""]
    expected += ["#print axioms " + n for n in sorted(individual)]
    require(public.read_text().splitlines() == expected, "joint queries")
    joint = readings(staged, "PublicCheck", individual)
    receipt = staged / "readings.json"
    require(individual == joint == json.loads(receipt.read_text()), "joint answers")
    require(file_id(receipt) == REPORTS, "report digest")
    require(file_id(staged / "Replay.lean") == DRIVER, "kernel driver")
    log = (staged / "kernel.log").read_text().strip().splitlines()
    require(len(log) == 3 and re.fullmatch(
        r"replay: 3097 project modules, 11041 in all; 78672 constants", log[0]), "kernel count")
    require(log[1] == "replay: the kernel accepts GoT.gapOfTheory : GoT.Stmt.Root; axioms "
            "#[propext, Classical.choice, Quot.sound]", "GoT replay")
    require(log[2] == "PASS BoundaryWords.verified : BoundaryWords.Claim and 757 local roots",
            "boundary reduction replay")
    require(binary_id(staged) == BINARY, "binary inventory")
    print(log[0])
    counts = Counter(tuple(row) for row in joint.values())
    print(f"report frequencies {sorted(counts.items())}")
    print(f"PASS both report sets match, sha256 {file_id(receipt)}")


def compare(staged, other):
    """For an independent run of this builder with the same toolchain."""
    require(not staged.samefile(other), "comparison needs two output directories")
    result = sha256()
    graph = json.loads((staged / "manifest.json").read_text())["graph"]
    for module in sorted(graph):
        for ext in [".lean", ".olean"]:
            path = Path(*module.split(".")).with_suffix(ext)
            data = (staged / path).read_bytes()
            require((other / path).read_bytes() == data, f"mismatch {path}")
            result.update(f"{module}{ext} {sha256(data).hexdigest()}\n".encode())
    require((staged / "PublicCheck.olean").read_bytes() ==
            (other / "PublicCheck.olean").read_bytes(), "joint mismatch")
    print(f"PASS {len(graph)} matching sources and objects, sha256 {result.hexdigest()}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("staged", type=Path)
    parser.add_argument("--compare", type=Path)
    args = parser.parse_args()
    audit(args.staged)
    if args.compare:
        audit(args.compare)
        compare(args.staged, args.compare)
