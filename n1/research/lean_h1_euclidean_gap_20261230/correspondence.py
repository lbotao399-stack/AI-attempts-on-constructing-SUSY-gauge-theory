"""Join the original H1 rubric to a saved run of its read-only h1_scope.lean.

Print one line per declared theorem. This checks a correspondence, not a proof.
Keep the original verifier and the proof build separate.
"""
import csv
import hashlib
import io
import json
from pathlib import Path
import re
import runpy
import sys


HERE = Path(__file__).resolve().parent
H = HERE.parent / "mass_gap_formal_20261227"
ROOT = HERE.parents[2]


def require(condition, key):
    if not condition:
        raise ValueError(key)


def blob(path):
    raw = path.read_bytes()
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def main(scope):
    data = json.loads((H / "evidence.json").read_bytes())
    verify = runpy.run_path(str(H / "verify.py"))
    with (H / "rubric.tsv").open(encoding="utf-8") as f:
        criteria = list(csv.DictReader(f, delimiter="\t"))
    verify["validate_gates"](criteria, data)
    require(data["completion"] is None, "This table predates a U1 dossier")
    nodes, axioms = {}, set()
    with scope.open(encoding="utf-8") as f:
        for line in f:
            tag, *args = line.rstrip("\n").split("\t")
            if tag == "NODE":
                module, n = args
                require(n not in nodes, n)
                nodes[n] = module
            elif tag == "AXIOM":
                axioms.add(args[0])
            else:
                require(tag in {"BODY", "TYPE"} and len(args) == 2, line)
    require(axioms == {"propext", "Classical.choice", "Quot.sound"}, "scope axioms")
    require(len(nodes) == 9268 and len(set(nodes.values())) == 1008, "scope size")
    modules = data["modules"]
    owner, graph = {}, {}
    for m, pin in modules.items():
        base = H if m.startswith("XuGap.") else ROOT / "lean"
        src = (base / m.replace(".", "/")).with_suffix(".lean")
        require(blob(src) == pin, m)
        code = verify["CLEAN"](src.read_text(encoding="utf-8"))
        graph[m] = re.findall(r"(?m)^import\s+([A-Za-z0-9_.]+)", code)
        for name in verify["DECL"].findall(code):
            n = m.split(".")[0] + "." + name
            require(n not in owner and nodes.get(n, m) == m, n)
            owner[n] = m
    head = data["evidence"]["H1"][1]
    require(head in nodes and len(owner) == 5062, head)
    imported = set()
    pending = [owner[head]]
    while pending:
        m = pending.pop()
        if m not in imported:
            imported.add(m)
            pending.extend(d for d in graph[m] if d in graph)
    require(len(imported) == 1243 and set(nodes.values()) <= imported, "imports")
    used = nodes.keys() & owner.keys()
    require(len(used) == 3540 and sum(m in imported for m in owner.values()) == 4666, "names")
    table = io.StringIO()
    print("id", "reference", "criterion", "review", "cited", "used", "imported", sep="\t", file=table)
    named = {}
    for row in criteria:
        key = row["id"]
        if key == "U1":
            continue
        review, *names = data["evidence"][key]
        require(review in data["reviews"] and names, key)
        for n in names:
            require(n in owner and n not in named, n)
            named[n] = key
        print(key, row["source"], row["criterion"], review, len(names),
              sum(n in used for n in names), sum(owner[n] in imported for n in names),
              sep="\t", file=table)
    require(table.getvalue() == (HERE / "GATES.tsv").read_text(encoding="utf-8"), "changed gate map")
    print("declaration", "owner", "blob", "gate", "imported", "used", sep="\t")
    for n, m in sorted(owner.items()):
        print(n, m, modules[m], named.get(n, ""), int(m in imported), int(n in used), sep="\t")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 -I -B correspondence.py SCOPE.tsv")
    main(Path(sys.argv[1]))
