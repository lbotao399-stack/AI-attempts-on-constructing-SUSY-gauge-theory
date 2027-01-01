"""Reconstruct the immutable Lean import closures from local Git objects."""

from graphlib import TopologicalSorter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess as sp

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
GOT = "3eff9b49f71c7342e4506a3a77fe5f5326bd45fb"
BASE = "fa3cc575c22a579d39aab5ec513fa9926e0292f7"
GO_DIR = "n1/research/gap_of_theory_20261227/"
GO_LOCK = "n1/research/mass_gap_h1_native_point_transfer_20261228/sources.json"
GOT_ID = "a824e79d003c31c7e7e6d97ec9757183b0876c7bc9c8a6e47626d1837449c2cd"
ENTRIES = ["LatticeOpen.Leaves", "LatticeDag.Ordered.Root", "LatticeDag.FreeLevel",
           "OneChoice.Split", "LatticeMove.Reflected"]
EXTERNAL = {"Mathlib", "Lean", "Init", "Std", "Batteries", "Aesop", "Qq"}


def check(ok, msg):
    if not ok:
        raise SystemExit("FAIL " + str(msg))


def digest(data):
    return sha256(data).hexdigest()


def dump(obj):
    return (json.dumps(obj, sort_keys=True, indent=2) + "\n").encode()


def pinned(data, value, label):
    actual = digest(data)
    check(actual == value, f"{label} expected {value}, got {actual}")
    return data


def project_imports(data):
    plain = re.sub(r"/-.*?-/|--[^\n]*", " ", data.decode(), flags=re.S)
    head = re.match(r"^(?:\s*import\s+\S+)*", plain).group()
    return [n for n in re.findall(r"import\s+(\S+)", head) if n.split(".")[0] not in EXTERNAL]


def git(*args, request=None):
    return sp.check_output(["git", *args], cwd=ROOT, input=request)


def tree(rev, paths=("n1/research", "lean")):
    result = {}
    for line in git("ls-tree", "-rz", rev, "--", *paths).split(b"\0"):
        if line:
            header, filename = line.decode().split("\t", 1)
            mode, kind, oid = header.split()
            if kind == "blob" and mode in ("100644", "100755"):
                result[filename] = oid
    return result


def blobs(index, paths):
    names = sorted(set(paths))
    check(all(p in index for p in names), "missing tracked input")
    request = "".join(index[p] + "\n" for p in names).encode()
    data = git("cat-file", "--batch", request=request)
    offset, out = 0, {}
    for p in names:
        end = data.index(b"\n", offset)
        oid, kind, size = data[offset:end].decode().split()
        check((oid, kind) == (index[p], "blob"), p)
        offset = end + 1 + int(size)
        check(data[offset:offset + 1] == b"\n", p)
        out[p] = data[end + 1:offset]
        offset += 1
    check(offset == len(data), "extra bytes after Git reply")
    return out


def historical():
    h = tree(GOT)
    support = blobs(h, [GO_LOCK, GO_DIR + "Replay.lean"])
    pinned(support[GO_LOCK], "174b0e0150d2372ae8469916d970af0264084ab40f5a1b5087694b0c08d6d4cf",
           "historical source lock")
    replay = pinned(support[GO_DIR + "Replay.lean"],
                    "3308f5939df3add0b4bc408e6719f9056d9385948560408fb86aaa7d5a433ad9",
                    "kernel replay")
    lock = json.loads(support[GO_LOCK])
    paths = {n: rec["path"] for n, rec in lock.items()}
    paths.update({p[len(GO_DIR):-5].replace("/", "."): p for p in h
                  if p.startswith(GO_DIR) and p.endswith(".lean")})
    raw = blobs(h, paths.values())
    todo, found = ["GapOfTheory"], {}
    while todo:
        name = todo.pop()
        if name in found:
            continue
        path = paths[name]
        body = raw[path]
        if name in lock:
            pinned(body, lock[name]["sha256"], name)
        found[name] = (GOT, path, h[path], body)
        todo += project_imports(body)
    check(len(found) == 2107, "historical closure")
    return found, replay


def manifest(mapping):
    return {
        "sources": {k: [rev, p, oid, digest(data)] for k, (rev, p, oid, data) in mapping.items()},
        "graph": {k: project_imports(v[3]) for k, v in mapping.items()},
    }


PATHS_ID = "88ed3f1a18f41eef6128618de2b33a9afe761fed546601351e39f9c8de35dc52"
BASE_ID = "461a16d11d73dbfd66721a4224a1b1f0492b1ad88c456bce5b269d7ac491272b"

JET_BASE = "06da70a5abe5318a3e86b43abfe54c377e56151b"
DERIVATIVE_DIR = "n1/research/mass_gap_u05_derivative_fields_20261231/"
INPUT_ID = "1a17812cfbdbebaf33eff604a02add84c2c94bd2001dada07079e0c7815546b3"

TOTAL_BASE = "02c0d9340bb75b56cd318cea21ff90b0130956fb"
TOTAL_DIR = "n1/research/mass_gap_u05_total_jets_20261231/"
TOTAL_ID = "1f889792e3774e236ffba59b5c8c8839b8eb839c26d9b36e65c6c19e94e19745"

TENSOR_BASE = "63eaab22c191b954bb02cd77bf0eb43920104d00"
TENSOR_DIR = "n1/research/mass_gap_u05_gauge_jets_20261231/"
TENSOR_ID = "248923cbde0d4e0fa450c02e0a7e846326664de3979290df5ee63e76b8bac18c"


def inputs():
    old, replay = historical()
    pinned(dump(manifest(old)), GOT_ID, "GapOfTheory dependency graph")
    tsv = pinned((HERE / "inputs.tsv").read_bytes(), PATHS_ID, "field input paths")
    rows = [row.split("\t") for row in tsv.decode().splitlines()]
    paths = dict(rows)
    check(len(paths) == len(rows) == 334 and not (old.keys() & paths.keys()), "input inventory")
    listing = tree(BASE)
    data = blobs(listing, paths.values())
    all_inputs = dict(old)
    for n, p in paths.items():
        all_inputs[n] = BASE, p, listing[p], data[p]
    meta = manifest(all_inputs)
    ordered = list(TopologicalSorter(meta["graph"]).static_order())
    reach = {"GapOfTheory", *ENTRIES}
    for n in reversed(ordered):
        if n in reach:
            reach.update(meta["graph"][n])
    check(set(ordered) == reach == all_inputs.keys(), "unused source or missing dependency")
    pinned(dump(meta), BASE_ID, "all inputs")
    deriv = tree(JET_BASE, paths=(DERIVATIVE_DIR,))
    source = {p: "DerivativeFields." + p[len(DERIVATIVE_DIR):-5]
              for p in deriv if p.endswith(".lean")}
    check(len(source) == 22, "derivative closure")
    for p, data in blobs(deriv, source).items():
        n = source[p]
        check(n not in all_inputs, "duplicate module " + n)
        all_inputs[n] = JET_BASE, p, deriv[p], data
    meta = manifest(all_inputs)
    ordered = list(TopologicalSorter(meta["graph"]).static_order())
    reach = {"DerivativeFields.Result"}
    for n in reversed(ordered):
        if n in reach:
            reach.update(meta["graph"][n])
    check(set(ordered) == reach == all_inputs.keys(), "incorrect derivative graph")
    pinned(dump(meta), INPUT_ID, "jet inputs")
    total = tree(TOTAL_BASE, paths=(TOTAL_DIR,))
    source = {p: "TotalJets." + p[len(TOTAL_DIR):-5]
              for p in total if p.endswith(".lean")}
    check(len(source) == 25, "total jet closure")
    for p, data in blobs(total, source).items():
        n = source[p]
        check(n not in all_inputs, "duplicate module " + n)
        all_inputs[n] = TOTAL_BASE, p, total[p], data
    meta = manifest(all_inputs)
    ordered = list(TopologicalSorter(meta["graph"]).static_order())
    reach = {"TotalJets.Result"}
    for n in reversed(ordered):
        if n in reach:
            reach.update(meta["graph"][n])
    check(set(ordered) == reach == all_inputs.keys(), "incorrect total jet graph")
    pinned(dump(meta), TOTAL_ID, "total jet inputs")
    tensor = tree(TENSOR_BASE, paths=(TENSOR_DIR,))
    source = {p: "TensorJets." + p[len(TENSOR_DIR):-5]
              for p in tensor if p.endswith(".lean")}
    check(len(source) == 16, "tensor jet closure")
    for p, data in blobs(tensor, source).items():
        n = source[p]
        check(n not in all_inputs, "duplicate module " + n)
        all_inputs[n] = TENSOR_BASE, p, tensor[p], data
    meta = manifest(all_inputs)
    ordered = list(TopologicalSorter(meta["graph"]).static_order())
    reach = {"TensorJets.Result"}
    for n in reversed(ordered):
        if n in reach:
            reach.update(meta["graph"][n])
    check(set(ordered) == reach == all_inputs.keys(), "incorrect tensor jet graph")
    pinned(dump(meta), TENSOR_ID, "tensor jet inputs")
    print(f"Inputs verified for {len(all_inputs)} modules, {TENSOR_ID}", flush=True)
    return {n: v[3] for n, v in all_inputs.items()}, meta, set(old), replay


if __name__ == "__main__":
    inputs()
