"""Read-only static audit from a Git object store. No checkout, build or Lean invocation."""

from collections import Counter
import csv, hashlib, io, json, re, subprocess, sys
from graphlib import TopologicalSorter
from fractions import Fraction as Q
from pathlib import Path

C = "5fa31f37472214c21bc8ca203415ab587ebfae4b"
D = "n1/research/mass_gap_physical_pair_slots_and_boundary_spectra_20261229"
T = "3ba56ce0e5ea3d41e99109b671833fb1422d6593"
repo = sys.argv[1] if len(sys.argv) > 1 else "."
if not __debug__:
    raise RuntimeError("Use Python without -O")


def git(*args):
    return subprocess.check_output(["git", "-C", repo, *args])


def read(p):
    return git("show", C + ":" + p)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def rows(data):
    return csv.DictReader(io.StringIO(data.decode()), delimiter="\t")


assert git("rev-parse", C + ":" + D).decode().strip() == T
files = {}
for line in git("ls-tree", "-r", C + ":" + D).decode().splitlines():
    meta, k = line.split("\t")
    data = read(D + "/" + k)
    assert meta == "100644 blob " + blob(data), k
    files[k] = data
assert len(files) == 58
assert sum(k.endswith(".md") for k in files) == 11
print("Tree", T, len(files), "verified blobs")
receipt = files["REPLAY.md"].decode()
for k, title in (
    ("verify.py", "Verifier"),
    ("sources.json", "Source lock"),
    ("lake-manifest.json", "Lake manifest"),
):
    data = files[k] if k in files else read("n1/research/mass_gap_formal_20261227/" + k)
    assert "| " + title + " | `" + sha(data) + "` |" in receipt
    if k != "verify.py":
        assert sha(data).encode() in files["verify.py"]
    print(title, sha(data))
spec = json.loads(files["sources.json"])
entry = "XuGap.PhysicalSlotsAndBoundary"
todo = [entry]
reached = set()
while todo:
    m = todo.pop()
    if m not in reached:
        reached.add(m)
        todo.extend(spec[m]["imports"])
assert (
    set(spec) == reached
    and len(
        tuple(
            TopologicalSorter({k: v["imports"] for k, v in spec.items()}).static_order()
        )
    )
    == 849
)
assert len(set(v["path"] for v in spec.values())) == len(spec)
kinds = Counter()
prints = 0
decl = []
local = set()
for m, i in spec.items():
    p = i["path"]
    own = p.startswith(D + "/")
    if own:
        k = p[len(D) + 1 :]
        assert k == m.replace(".", "/") + ".lean"
        local.add(k)
        data = files[k]
    else:
        data = read(p)
    assert sha(data) == i["sha256"], p
    code = data.decode()
    plain = re.sub(r"/-.*?-/|--[^\n]*", "", code, flags=re.S)
    ims = [
        x
        for x in re.findall(r"(?m)^import\s+([\w.]+)", plain)
        if x.split(".")[0] not in {"Lean", "Init", "Mathlib", "Batteries"}
    ]
    assert ims == i["imports"], p
    assert not re.search(
        r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|opaque)\b", plain
    ), p
    names = re.findall(r"(?m)^#print axioms\s+([\w.']+)\s*$", plain)
    assert len(names) == len(set(names)) == i["prints"], p
    prints += len(names)
    if own:
        if m != entry:
            (ns,) = re.findall(r"(?m)^namespace (\S+)", plain)
            labels = {
                ns + "." + n: typ
                for typ, n in re.findall(r"(?m)^(theorem|def) (\S+)", plain)
            }
            assert all(x in labels for x in names), m
            assert all(x in names for x, t in labels.items() if t == "theorem"), m
            kinds.update(labels[n] for n in names)
        decl.extend((n, m) for n in names)
        assert m == entry or names
assert local == {k for k in files if k.endswith(".lean")}
assert len(local) == 38 and len(spec[entry]["imports"]) == 5
idx = [(r["declaration"], r["module"]) for r in rows(files["declarations.tsv"])]
assert (
    sorted(idx) == sorted(decl)
    and len(set(n for n, m in decl)) == len(decl) == 247
    and prints == 4469
)
print(
    "Reachable",
    len(spec),
    "query sites",
    prints,
    "local modules incl entry",
    len(local),
    "indexed",
    len(idx),
)
print("Local query counts", sorted(Counter(m[:14] for n, m in decl).items()))
assert kinds == {"theorem": 238, "def": 9}
print("Local queried names", dict(kinds))
pins = {}
different = Counter()
rowcount = 0
for k, data in files.items():
    if not k.endswith("SOURCES.tsv"):
        continue
    table = list(rows(data))
    rowcount += len(table)
    for j, row in enumerate(table, 2):
        p = row["path"]
        assert row["commit"] == "efbafbcb5022c49b38caa9f1a00ebfb419678dd5"
        if p not in pins:
            b = read(p)
            pins[p] = (blob(b), sha(b), b.count(b"\n") + int(not b.endswith(b"\n")))
        a, h, n = pins[p]
        if (a, h) != (row["blob"], row["sha256"]):
            different[p] += 1
        for item in row["lines"].split(","):
            x, *ys = map(int, item.split("-"))
            assert 1 <= x <= (ys or [x])[0] <= n, (k, j, p, item, n)
    print(k, len(table), "records")
assert (rowcount, len(pins)) == (214, 138)
assert different == {
    "n1/milestones/ledger.json": 2,
    "n1/research/mass_gap_h1_u1_progress_20261228/SCORE.md": 6,
}
print(
    "Historical references compared at reviewed commit",
    rowcount,
    "rows",
    len(pins),
    "paths",
)
print("Different bytes at reviewed commit vs historical table", dict(different))
# Independent checks on particular constants. These finite tests are not general proofs.
assert Q(2, 3) ** 2 <= Q(11, 24) and Q(3, 2) ** 2 >= 2
assert Q(2, 3) - Q(3, 64) - Q(1, 64) == Q(29, 48) > Q(3, 5) * (1 + Q(6, 1024))
e = Q(1, 4096)
t = 2 * e
assert t <= Q(1, 1024) and 12 * (e + 32 * t) * t <= e and 1 - (e / 16) ** 2 >= Q(1, 4)
a = Counter({0: 1})
for _ in range(4):
    a = Counter({x: sum(a[x - i] for i in (-1, 0, 1)) for x in range(-4, 5)})
assert [a[j] for j in range(3)] == [19, 16, 10]
assert 9 * Q(sum(a[j] for j in range(3)), sum(a.values())) ** 4 == Q(625, 729)
# A rational block at one open, one critical and one supercritical slope.
c, sine = Q(3, 5), Q(4, 5)
assert c**2 + sine**2 == 1


def missing_fraction(b, r):
    leading = (c - sine * r) ** 2
    return leading / (leading + b**2 - r**2)


b = Q(1, 2)
assert missing_fraction(b, sine * b**2 / c) == 1 - b**2 / ((1 + b**2) * c**2)
b = c / sine
assert c - sine * b == 0 and c + sine * b == 2 * c
assert 0 < missing_fraction(b, b - Q(1, 1000)) < missing_fraction(b, b - Q(1, 100))
assert missing_fraction(1, b) == 0
assert Q(3, 2) * Q(22, 3) - 9 == 2 and Q(3, 2) * Q(22, 3) + 9 == 20
print("Reader, four-draw, graph endpoint and split scalar checks passed")
tsv = Path(__file__).with_name("SOURCES.tsv")
seen = {}
for row in rows(tsv.read_bytes()):
    p = row["path"]
    assert row["commit"] == C and p not in seen
    seen[p] = row["lines"]
    if p in pins:
        a, h, n = pins[p]
    else:
        b = files[p[len(D) + 1 :]] if p.startswith(D + "/") else read(p)
        a, h, n = blob(b), sha(b), len(b.splitlines())
    assert (a, h) == (row["blob"], row["sha256"]), p
    for item in row["lines"].split(","):
        x, *ys = map(int, item.split("-"))
        assert 1 <= x <= (ys or [x])[0] <= n, (p, item, n)
assert {D + "/" + k for k in files} <= seen.keys()
assert len(seen) == 132
print("Review inventory", len(seen), "rows verified")


def ranges(rs):
    """Inclusive line ranges from the source table or the Markdown report."""
    covered = set()
    for item in rs.replace("–", "-").split(","):
        start, *end = map(int, item.split("-"))
        stop = end[0] if end else start
        assert len(end) <= 1 and 1 <= start <= stop, item
        covered.update(range(start, stop + 1))
    return covered


review = tsv.with_name("PEER_SCOPE.md").read_text(encoding="utf-8")
assert all(v in review for v in (C, D, T))
assert review.count("independent GPT-6.3 Astra AI reviewer, separate from proof writer, "
                    "same model family, no maintainer or grading authority") == 1
references = re.findall(r"`([\w./-]+):([\d,–-]+)`", review)
for ref, span in references:
    if ref == "U01":
        ref = "ActualFiniteSU2OverlapU01.lean"
    elif re.fullmatch(r"\d+[A-Z]\w+", ref):
        ref = "XuGap/Sprint" + ref + ".lean"
    elif "." not in ref:
        ref += ".lean"
    if D + "/" + ref in seen:
        options = [D + "/" + ref]
    else:
        options = [p for p in seen if p == ref or p.endswith("/" + ref)]
    assert len(options) == 1, (ref, options)
    assert ranges(span) <= ranges(seen[options[0]]), (ref, span)
assert len(references) > 100
print("Review references within recorded ranges", len(references))
