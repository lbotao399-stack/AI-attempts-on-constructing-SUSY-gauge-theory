"""Recount declarations and audit a retained verify.py output without importing the builder."""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

SOURCE = Path(__file__).resolve().parent
EXPECTED = "0497a49dd4a64899bab8fed406666c821b8e676f2012209bf05d77b1d40da6cd"
KINDS = Counter(theorem=463, abbrev=11, structure=11, inductive=1, **{"def": 167})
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
    todo = ["MassLift.Conclusion"]
    while todo:
        key = todo.pop()
        if key not in reach:
            reach.add(key)
            todo.extend(graph[key])
    require(len(reach) == 2463 and reach == graph.keys() == meta["sources"].keys(),
            "source closure")
    counts = Counter()
    groups = {}
    for key in sorted(reach):
        path = staged.joinpath(*key.split(".")).with_suffix(".lean")
        data = meta["sources"][key]
        require(file_id(path) == data[-1], f"wrong staged source {key}")
        obj = path.with_suffix(".olean")
        require(obj.is_file() and obj.stat().st_size > 0, f"missing object {key}")
        if not key.startswith("MassLift."):
            continue
        require(data[0] == path.name and file_id(SOURCE / path.name) == data[-1], key)
        expected = []
        lines = path.read_text().splitlines()
        for line in lines:
            words = line.split()
            if line and line[0].isalpha() and words[0] in KINDS:
                counts[words[0]] += 1
                expected.append("MassLift." + words[1])
        questions = [s.split()[-1] for s in lines if s.startswith("#print axioms ")]
        require(expected and expected == questions == meta["queries"][key],
                f"declaration inventory {key}")
        groups[key] = expected
    require(set(SOURCE.glob("*.lean")) ==
            {SOURCE / (name.split(".")[-1] + ".lean") for name in groups}, "local files")
    require(len(groups) == 121 and counts == KINDS, f"inventory {counts}")
    require(groups == meta["queries"], "coverage")
    print(f"{len(reach)} source files and objects, {sum(map(len, graph.values()))} imports")
    print(f"{len(groups)} local modules, {sum(counts.values())} items {dict(counts)}")
    return groups


def readings(staged, key, names):
    data = (staged / "reports" / f"{key}.log").read_text()
    blocks = re.split(r"(?=^'MassLift\.)", data, flags=re.MULTILINE)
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


def audit(staged):
    groups = members(staged)
    individual = {}
    for key, names in groups.items():
        row = readings(staged, key, names)
        require(not (individual.keys() & row.keys()), f"duplicate in {key}")
        individual.update(row)
    public = staged / "PublicCheck.lean"
    require(public.with_suffix(".olean").stat().st_size > 0, "joint object")
    expected = ["import MassLift.Conclusion", ""]
    expected += ["#print axioms " + n for n in sorted(individual)]
    require(public.read_text().splitlines() == expected, "joint queries")
    joint = readings(staged, "PublicCheck", individual)
    receipt = staged / "readings.json"
    require(individual == joint == json.loads(receipt.read_text()), "joint answers")
    counts = Counter(tuple(row) for row in joint.values())
    print(f"report frequencies {sorted(counts.items())}")
    print(f"PASS both report sets match, sha256 {file_id(receipt)}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("staged", type=Path)
    audit(parser.parse_args().staged)
