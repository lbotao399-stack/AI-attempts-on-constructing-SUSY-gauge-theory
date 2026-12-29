"""Read the frozen Git objects from the repository root.

Run with python3 -I -B, without -O. Compare with the adjacent SOURCES.tsv.
The simple source scanner is specific to this tree. It does not elaborate Lean.
"""

import csv
import hashlib
import io
import json
import re
import subprocess
from collections import Counter
from graphlib import TopologicalSorter
from pathlib import Path

H = "5fa31f37472214c21bc8ca203415ab587ebfae4b"
D = "n1/research/mass_gap_coincident_and_separated_ward_measurements_20261229"
T = "6518d24a34586bdf70900dafe6103470fc721613"
OUT = Path(__file__).resolve().parent
files = {}
roles = {}


def read(path, role):
    roles.setdefault(path, set()).add(role)
    if path not in files:
        files[path] = subprocess.check_output(
            ["git", "-C", ".", "show", H + ":" + path]
        )
    return files[path]


def oid(kind, data):
    return hashlib.sha1(f"{kind} {len(data)}\0".encode() + data).digest()


def tree(path):
    data = b""
    for item in (
        subprocess.check_output(
            ["git", "-C", ".", "show", H + ":" + path]
        )
        .decode()
        .splitlines()[2:]
    ):
        sub = path + "/" + item.rstrip("/")
        directory = item.endswith("/")
        data += (
            ("40000 " if directory else "100644 ") + item.rstrip("/") + "\0"
        ).encode()
        data += tree(sub) if directory else oid("blob", read(sub, "review tree"))
    return oid("tree", data)


def sha(data):
    return hashlib.sha256(data).hexdigest()


if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")
assert tree(D).hex() == T
print("Reconstructed tree", T, "files", len(files))
manifest = read(
    "n1/research/mass_gap_formal_20261227/lake-manifest.json", "manifest digest"
)
lock = files[D + "/sources.json"]
verify = files[D + "/verify.py"]
for blob in (manifest, lock, verify):
    assert sha(blob).encode() in files[D + "/REPLAY.md"]
for blob in (manifest, lock):
    assert sha(blob).encode() in verify
spec = json.loads(lock)
edges, public, local = {}, set(), set()
definitions = {}
for name, row in spec.items():
    path = row["path"]
    b = read(path, "module lock")
    assert sha(b) == row["sha256"], path
    src = re.sub(r"/-.*?-/|--[^\n]*", "", b.decode(), flags=re.S)
    assert not re.search(
        r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|opaque)\b", src
    ), path
    edges[name] = [
        x
        for x in re.findall(r"(?m)^import\s+([\w.]+)", src)
        if x.partition(".")[0] not in ("Mathlib", "Lean", "Init", "Batteries")
    ]
    assert edges[name] == row["imports"] and set(edges[name]) <= spec.keys()
    checks = re.findall(r"(?m)^#print axioms\s+([\w.']+)\s*$", src)
    assert len(set(checks)) == len(checks) == row["prints"]
    if path.startswith(D + "/"):
        assert path == D + "/" + name.replace(".", "/") + ".lean"
        local.add(path)
        public.update((item, name) for item in checks)
        scope = []
        for line in src.splitlines():
            start = re.fullmatch(r"namespace (\S+)", line.strip())
            if start:
                scope.append(start.group(1))
            elif re.fullmatch(r"(?:noncomputable )?section(?: \S+)?", line.strip()):
                scope.append("")
            elif re.fullmatch(r"end(?: \S+)?", line.strip()):
                scope.pop()
            decl = re.match(
                r"^(?:noncomputable )?(def|theorem|lemma|abbrev|structure) +([\w.']+)",
                line,
            )
            if re.search(
                r"\b(?:def|theorem|lemma|abbrev|structure|instance|class|inductive|example)\b",
                line,
            ):
                assert decl or line.startswith("attribute [local instance] "), (
                    path,
                    line,
                )
            if decl:
                key = ".".join(filter(None, scope + [decl.group(2)]))
                assert key not in definitions, key
                definitions[key] = (decl.group(1), name)
        assert not any(scope), (path, scope)
assert local == {p for p in files if p.startswith(D + "/") and p.endswith(".lean")}
seen = set()
list(TopologicalSorter(edges).static_order())
todo = ["XuGap.PhysicalWardMeasurements"]
while todo:
    m = todo.pop()
    if m not in seen:
        seen.add(m)
        todo.extend(edges[m])
assert seen == spec.keys()
pairs = [
    tuple(line.split("\t"))
    for line in files[D + "/declarations.tsv"].decode().splitlines()[1:]
]
assert (
    len(set(x for x, y in pairs)) == len(pairs) == len(public) and set(pairs) == public
)
print(
    len(seen),
    "modules",
    len(local),
    "local including entry",
    sum(x["prints"] for x in spec.values()),
    "queries",
    len(public),
    "local",
)
targets = dict(pairs)
missing = definitions.keys() - targets.keys()
external = targets.keys() - definitions.keys()
print(
    "Directly named local declarations",
    len(definitions),
    dict(Counter(d[0] for d in definitions.values())),
)
print(
    "Without direct query",
    len(missing),
    dict(Counter(definitions[k][0] for k in sorted(missing))),
)
assert all(definitions[key][0] in ("def", "structure") for key in missing)
assert external == {"XuGap.ActualU03WardMass948.wardMass"}
for key in sorted(external):
    print("Nonlocal target", key, targets[key])
for key in sorted(targets.keys() & definitions.keys()):
    if definitions[key][1] != targets[key]:
        print("Different query site", key, definitions[key][1], targets[key])
refcount = 0
changes = Counter()
ranges = {}
for source in sorted(p for p in files if p.endswith("/SOURCES.tsv")):
    for row in csv.DictReader(io.StringIO(files[source].decode()), delimiter="\t"):
        refcount += 1
        p = row["path"]
        b = read(p, "citation identity")
        ranges.setdefault(p, set()).add(row["lines"])
        if oid("blob", b).hex() != row["blob"] or sha(b) != row["sha256"]:
            changes[p, row["commit"]] += 1
        assert max(map(int, re.findall(r"\d+", row["lines"])), default=0) <= len(
            b.splitlines()
        ), (p, row["lines"])
print(refcount, "citation rows", len(ranges), "distinct cited paths")
for (p, rev), count in sorted(changes.items()):
    print("Reviewed version differs from citation at", rev, p, count, "rows")
print("Frozen paths inventoried", len(files))

# Keep the reviewer's explicit references distinct from the submission's tables.
review = (OUT / "PEER_SCOPE.md").read_text()
passages = {}
reference = re.compile(
    r"\b([A-Za-z0-9_/-]+?\.(?:md|lean|tsv|py)|(?:01|40|42)[A-Z][a-zA-Z0-9_]+"
    r"|Energy[A-Z][a-zA-Z]+|ZeroEnergy[A-Z][a-zA-Z]+|Vacuum)"
    r"\x60?(?: lines)? (\d+(?:–\d+)?(?:,\d+(?:–\d+)?)*)"
)
for label, lines in reference.findall(review):
    if label == "Vacuum":
        label = "overlap_vacuum_energy_zero_dec26.md"
    elif label.startswith(("Energy", "ZeroEnergy")) and "." not in label:
        label = "OriginalU05" + label + "851.lean"
    elif "." not in label:
        label = "Sprint" + label + ".lean"
    if label in {"README.md", "REPLAY.md", "verify.py", "declarations.tsv"}:
        label = D + "/" + label
    matched = [p for p in files if ("/" + p).endswith("/" + label)]
    assert len(matched) == 1, (label, matched)
    p = matched[0]
    for part in lines.split(","):
        bounds = list(map(int, part.split("–")))
        assert 1 <= bounds[0] <= bounds[-1] <= len(files[p].splitlines()), (p, part)
        passages.setdefault(p, set()).add((bounds[0], bounds[-1]))
print("Paths with line references in review", len(passages))
with io.StringIO() as f:
    print(
        "path",
        "commit",
        "blob",
        "sha256",
        "lines",
        "use",
        "review_passages",
        "cited_ranges_in_submission",
        sep="\t",
        file=f,
    )
    for p, b in sorted(files.items()):
        print(
            p,
            H,
            oid("blob", b).hex(),
            sha(b),
            "1-" + str(len(b.splitlines())),
            ", ".join(sorted(roles[p])),
            ",".join(
                str(a) if a == z else f"{a}-{z}" for a, z in sorted(passages.get(p, []))
            ),
            " | ".join(sorted(ranges.get(p, []))) or "-",
            sep="\t",
            file=f,
        )
    assert f.getvalue().encode() == (OUT / "SOURCES.tsv").read_bytes()
