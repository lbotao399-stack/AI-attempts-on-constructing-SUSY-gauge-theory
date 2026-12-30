"""Recount declarations and audit a retained verify.py output without importing the builder."""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

SOURCE = Path(__file__).resolve().parent
EXPECTED = "ef372acc1712d975b2810b774fb4b6a719d881afef546e1c12250b814157d0e9"
DRIVER = "718f2636cecb7cb008d606b8840c4032b0dc6c7e98f7bca553296ba86d6ff09b"
ROSTER = "6f5a4bbc20488c4ad2ed9000812fa86d2beb0ded164835c6de3052a53b586957"
HISTORY = "3eff9b49f71c7342e4506a3a77fe5f5326bd45fb"
REPORTS = "f6731c91153f76b697c526f6b7d595d36cf96147ba7c4ef582fe979e524ce205"
KINDS = Counter(theorem=370, abbrev=5, structure=9, **{"def": 128})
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
    todo = ["PositiveMass.Result"]
    while todo:
        key = todo.pop()
        if key not in reach:
            reach.add(key)
            todo.extend(graph[key])
    require(len(reach) == 2432 and reach == graph.keys() == meta["sources"].keys(),
            "source closure")
    counts = Counter()
    groups, roots = {}, {}
    for key in sorted(reach):
        path = staged.joinpath(*key.split(".")).with_suffix(".lean")
        data = meta["sources"][key]
        require(file_id(path) == data[-1], f"wrong staged source {key}")
        obj = path.with_suffix(".olean")
        require(obj.is_file() and obj.stat().st_size > 0, f"missing object {key}")
        if not key.startswith(("OrderedMass.", "PositiveMass.")):
            continue
        prefix = key.split(".")[0]
        live = SOURCE if prefix == "OrderedMass" else SOURCE / "positive"
        local = live / path.name
        require(data[0] == local.relative_to(SOURCE).as_posix() and file_id(local) == data[-1], key)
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
    require(set(SOURCE.glob("*.lean")) | set((SOURCE / "positive").glob("*.lean")) ==
            {SOURCE / meta["sources"][name][0] for name in groups}, "local files")
    require(len(groups) == 95 and counts == KINDS, f"inventory {counts}")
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
    blocks = re.split(r"(?=^'(?:OrderedMass|PositiveMass)\.)", data, flags=re.MULTILINE)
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
    expected = ["import PositiveMass.Result", ""]
    expected += ["#print axioms " + n for n in sorted(individual)]
    require(public.read_text().splitlines() == expected, "joint queries")
    joint = readings(staged, "PublicCheck", individual)
    receipt = staged / "readings.json"
    require(individual == joint == json.loads(receipt.read_text()), "joint answers")
    require(file_id(receipt) == REPORTS, "report digest")
    require(file_id(staged / "Replay.lean") == DRIVER, "kernel driver")
    log = (staged / "kernel.log").read_text().strip().splitlines()
    # Two exact clean replays of the pinned source/driver differ by 18 historical
    # library constants (author 76374, independent empty-kernel reviewer 76356).
    # Keep both observed counts; the pinned closure, named theorem verdicts,
    # and all 512 local reports are verified independently above and below.
    require(len(log) == 3 and re.fullmatch(
        r"replay: 2432 project modules, 10376 in all; (?:76374|76356) constants", log[0]),
        "kernel count")
    require(log[1] == "replay: the kernel accepts GoT.gapOfTheory : GoT.Stmt.Root; axioms "
            "#[propext, Classical.choice, Quot.sound]", "GoT replay")
    require(log[2] == "PASS PositiveMass.verified : PositiveMass.Claim and 512 local roots",
            "comparison replay")
    print(log[0])
    counts = Counter(tuple(row) for row in joint.values())
    print(f"report frequencies {sorted(counts.items())}")
    print(f"PASS both report sets match, sha256 {file_id(receipt)}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("staged", type=Path)
    audit(parser.parse_args().staged)
