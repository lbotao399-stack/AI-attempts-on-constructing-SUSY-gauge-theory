"""Recount declarations and audit a retained verify.py output without importing the builder."""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

SOURCE = Path(__file__).resolve().parent
EXPECTED = "06fee511037fd26ac614c557dc837230fcacae38527bd5ebe5f98749afe1e5fa"
DRIVER = "c8c802b54abf37aaa1754c6da2ce02e2d419c319622bef4211ab272be77b9834"
ROSTER = "88d0f9b02f0a1978f517e7319a5d646937991ea95e436a22ea8e31fc1cd0a425"
HISTORY = "3eff9b49f71c7342e4506a3a77fe5f5326bd45fb"
REPORTS = "d4580d40e34a8b8535fed17af5003cd2f46f0e2de9ec4cdebe190679fabb04c7"
BINARY = "03513dfaa787f9e7c64bb3ec1c02e84592980f3b84569986efc95584b597049e"
KINDS = Counter(theorem=65, structure=1, **{"def": 20})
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
    todo = ["OriginalFields.Result"]
    while todo:
        key = todo.pop()
        if key not in reach:
            reach.add(key)
            todo.extend(graph[key])
    require(len(reach) == 3568 and reach == graph.keys() == meta["sources"].keys(),
            "source closure")
    counts = Counter()
    groups, roots = {}, {}
    for key in sorted(reach):
        path = staged.joinpath(*key.split(".")).with_suffix(".lean")
        data = meta["sources"][key]
        require(file_id(path) == data[-1], f"wrong staged source {key}")
        obj = path.with_suffix(".olean")
        require(obj.is_file() and obj.stat().st_size > 0, f"missing object {key}")
        if not key.startswith("OriginalFields."):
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
    require(len(groups) == 22 and counts == KINDS, f"inventory {counts}")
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
    blocks = re.split(r"(?=^'OriginalFields\.)", data, flags=re.MULTILINE)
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
    expected = ["import OriginalFields.Result", ""]
    expected += ["#print axioms " + n for n in sorted(individual)]
    require(public.read_text().splitlines() == expected, "joint queries")
    joint = readings(staged, "PublicCheck", individual)
    receipt = staged / "readings.json"
    require(individual == joint == json.loads(receipt.read_text()), "joint answers")
    require(file_id(receipt) == REPORTS, "report digest")
    require(file_id(staged / "Replay.lean") == DRIVER, "kernel driver")
    log = (staged / "kernel.log").read_text().strip().splitlines()
    require(len(log) == 3 and re.fullmatch(
        r"replay: 3568 project modules, 11512 in all; 77290 constants", log[0]), "kernel count")
    require(log[1] == "replay: the kernel accepts GoT.gapOfTheory : GoT.Stmt.Root; axioms "
            "#[propext, Classical.choice, Quot.sound]", "GoT replay")
    require(log[2] == "PASS OriginalFields.verified : OriginalFields.Claim and 86 local roots",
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
