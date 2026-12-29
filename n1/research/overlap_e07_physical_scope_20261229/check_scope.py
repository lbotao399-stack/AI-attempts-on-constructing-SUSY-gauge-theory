#!/usr/bin/env python3
"""Reproduce the source comparison. This does not adjudicate any grade."""
import hashlib
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BASE = "a46a9039c29758ef916a25de513c31ee056b09d5"
OLD = "b007dc5e95d9b7c18fc324723ae16345f685c1ff"
REVIEWED = "d882a6a52d6fd4c3b1b2e3b11c24d4f95615f6c6"
PACKET = "n1/research/overlap_e08_same_source_coincidences_20261229"
TREE = "530492205602e5b552a7ce9efc9b9de9d087d980"
CATALOG = "n1/milestones/catalog.md"
OV = "n1/research/overlap_adjoint_20261205"
CHECKS = ("breaking_multiple_dec28", "breaking_measured_coefficients_dec29",
          "local_breaking_expansion_dec29", "local_ward_dec28", "local_ward_force_dec28",
          "complete_breaking_dec26")


def git(*args, stdin=None):
    return subprocess.check_output(["git", *args], cwd=ROOT, input=stdin)


def blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def proof_paths():
    paths = {f"{OV}/check_overlap_{s}.py" for s in CHECKS}
    paths.add(PACKET + "/verify.py")
    count = 0
    for file in sorted(HERE.glob("*.md")):
        s = file.read_text()
        math = re.sub(r"~~~.*?~~~", "", s, flags=re.S)
        if math.count("$") % 2 or math.count("$$") % 2:
            raise ValueError(f"Check math delimiters in {file.name}")
        for link in re.findall(r"\]\(([^()\s]+)\)", s):
            if link.startswith("https://"):
                continue
            p = (HERE / link).resolve(strict=True)
            if not p.is_file() or not p.is_relative_to(ROOT):
                raise ValueError(link)
            if not p.is_relative_to(HERE):
                paths.add(p.relative_to(ROOT).as_posix())
            count += 1
    return paths, count


def pins(paths):
    specs = "".join(f"{BASE}:{s}\n" for s in sorted(paths)).encode()
    output = git("cat-file", "--batch-check=%(objectname)", stdin=specs)
    items = dict(zip(sorted(paths), output.decode().splitlines(), strict=True))
    if not all(re.fullmatch("[0-9a-f]{40}", n) for n in items.values()):
        raise ValueError("Unresolved input")
    return items


def extract(text, start, end):
    if text.count(start) != 1:
        raise ValueError(start)
    return text.split(start)[1].split(end, 1)[0]


def statements(text):
    parent = extract(text, "\n### E07\n", "\n#### E07.1\n")
    yield parent.split("**Full credit requires:**\n")[1].split("**Additional hypotheses")[0]
    for num in (1, 2):
        part = extract(text, f"\n#### E07.{num}\n", "\n###")
        yield part.split("**Full part acceptance:**\n")[1].split(
            "**Native original part acceptance:**")[0]
        yield part.split("**Adjoint overlap part acceptance:**\n")[1].split("**Assessment:**")[0]


def main():
    paths, count = proof_paths()
    expected = pins(paths)
    if (HERE / "sources.txt").read_text() != "".join(
            f"{sha}  {path}\n" for path, sha in expected.items()):
        raise ValueError("Manifest differs from referenced source list at input commit")
    for path, sha in expected.items():
        # The catalog can change on every subsequent map. Compare its original
        # clauses in Git below, independently of the active branch's assessment.
        if not path.startswith("n1/milestones/") and blob(ROOT / path) != sha:
            raise ValueError(f"Use the input revision for {path}")
    for rev in (BASE, REVIEWED):
        if git("rev-parse", f"{rev}:{PACKET}").decode().strip() != TREE:
            raise ValueError(f"Different coincident-source packet at {rev}")
    print(f"PASS {count} local links, {len(expected)} original blobs and reviewed tree {TREE}")
    old = list(statements(git("cat-file", "blob", OLD).decode()))
    new = list(statements(git("show", f"{BASE}:{CATALOG}").decode()))
    if len(old) != 5 or old != new or any(len(t) < 90 for t in old):
        raise ValueError("Frozen criterion or route differs")
    print("PASS five identical sections, E07 and both leaves with both adjoint instructions")


if __name__ == "__main__":
    main()
