"""Read a completed build independently of the inventory, builder and driver generator."""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

SOURCE = Path(__file__).resolve().parent
FIELDS = "LatticeGap.Fields"
DRIVER = "3bb25bbcc9d46ed63a5fd052a45bfb38070bdb81d5db8ca8e297de1192c2cbbf"
LOCKS = {283: "069f85f179b236851c65cea087c95169aeb4ccb849c151d85ae45dcd5751540a",
         284: "cebc1016bff6ee96082b201a682ba957f8bbf8990e810704d1d8ee7d2bcab54c"}
RESULT = "abcdcc00ec23e80f7ad892558e167fb47703daa3190a9b8d4a0b3943b1978a0d"
KINDS = Counter(theorem=163, structure=6, **{"def": 68})
ALLOWED = {"Classical.choice", "Quot.sound", "propext"}
PREFIX = "XuGap.LocalIndex."


def require(ok, reason):
    if not ok:
        raise SystemExit(f"FAIL {reason}")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def module(name):
    return name if name == FIELDS else "XuGap." + name


def sources(stage):
    path = stage / "manifest.json"
    data = json.loads(path.read_bytes())
    require(LOCKS.get(len(data)) == digest(path), "manifest")
    modules = [module(k) for k in sorted(data)]
    require(modules == (stage / "modules.txt").read_text().splitlines(), "module list")
    reach, stack = set(), ["TransportAll"]
    while stack:
        name = stack.pop()
        if name not in reach:
            stack.extend(data[name]["imports"])
            reach.add(name)
    require(reach == data.keys(), "unreachable module")
    counts = Counter()
    groups, roots = {}, {}
    for name, row in data.items():
        path = stage.joinpath(*module(name).split(".")).with_suffix(".lean")
        require(digest(path) == row["sha256"], name)
        require(path.with_suffix(".olean").stat().st_size > 0, name)
        lines = path.read_text().splitlines()
        imports = sorted(line.split()[1].removeprefix("XuGap.") for line in lines
                         if line.startswith(("import XuGap.", "import LatticeGap.")))
        require(imports == row["imports"], f"imports {name}")
        if not name.startswith("Transport"):
            continue
        require(digest(SOURCE / path.name) == row["sha256"], f"local {name}")
        entries = []
        for line in lines:
            words = line.split()
            if line and line[0].isalpha() and words[0] in KINDS:
                kind, item = words[0], PREFIX + words[1]
                require(item not in roots, item)
                counts[kind] += 1
                entries.append(item)
                roots[item] = " ".join([module(name), kind, item])
        printed = [s.split()[-1] for s in lines if s.startswith("#print axioms ")]
        require(entries == printed and sorted(entries) == row["reports"], f"roots {name}")
        groups[name] = entries
    require({p.stem for p in SOURCE.glob("*.lean")} == groups.keys(), "sources")
    require(len(groups) == 47 and counts == KINDS, f"inventory {counts}")
    require((stage / "roots.txt").read_text().splitlines() == [roots[k] for k in sorted(roots)],
            "root roster")
    borrowed = (stage / "reused.txt").read_text().splitlines()
    require(not borrowed or borrowed == sorted(data.keys() - groups.keys()),
            "reuse list")
    print(f"{len(data)} sources, {sum(len(v['imports']) for v in data.values())} imports, "
          f"{len(borrowed)} reused inputs")
    print(f"{len(groups)} local modules, {sum(counts.values())} items {dict(counts)}")
    return groups, len(data)


def readings(staged, key, names):
    data = (staged / "reports" / f"{key}.log").read_text()
    blocks = re.split(r"(?=^'XuGap\.LocalIndex\.)", data, flags=re.MULTILINE)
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


def audit(stage):
    groups, total = sources(stage)
    solo = {}
    for key, names in groups.items():
        row = readings(stage, key, names)
        require(not (solo.keys() & row.keys()), f"duplicate in {key}")
        solo.update(row)
    public = stage / "Joint.lean"
    require(public.with_suffix(".olean").stat().st_size > 0, "joint object")
    commands = ["import XuGap.TransportAll", "open XuGap.LocalIndex",
                "example : XuGap.LocalIndex.FullClaim := XuGap.LocalIndex.full"]
    commands.extend("#print axioms " + n for n in sorted(solo))
    require(public.read_text().splitlines() == commands, "joint queries")
    joint = readings(stage, "Joint", solo)
    require(joint == solo, "joint answers")
    fingerprint = sha256(json.dumps(joint, sort_keys=True).encode()).hexdigest()
    require(fingerprint == RESULT, "report hash")
    print(f"report frequencies {sorted(Counter(tuple(row) for row in joint.values()).items())}")
    require(digest(stage / "Replay.lean") == DRIVER, "kernel driver")
    require((stage / "kernel.log").is_file(), "missing kernel result")
    log = (stage / "kernel.log").read_text().strip().splitlines()
    theorem = "XuGap.LocalIndex.full : XuGap.LocalIndex.FullClaim"
    require(len(log) == 3 and re.fullmatch(
        rf"replay: {total} project modules, \d+ in all; \d+ constants", log[0]), "closure log")
    require(log[1] == "replay: the kernel accepts " + theorem +
            "; axioms #[propext, Classical.choice, Quot.sound]", "axioms")
    require(log[2] == f"PASS {theorem}, {len(solo)} checked declarations", "replay log")
    print(log[0])
    print(f"PASS exact roster and matching reports {fingerprint}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    audit(parser.parse_args().stage)
