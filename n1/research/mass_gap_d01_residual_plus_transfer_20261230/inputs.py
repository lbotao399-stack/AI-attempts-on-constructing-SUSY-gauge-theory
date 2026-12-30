"""Reconstruct the two immutable Lean import closures from local Git objects."""

from graphlib import TopologicalSorter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess as sp

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
GOT = "3eff9b49f71c7342e4506a3a77fe5f5326bd45fb"
DAG = "99e6d7ae646e67eaa47b7527776f901be300a7b6"
GO_DIR = "n1/research/gap_of_theory_20261227/"
GO_LOCK = "n1/research/mass_gap_h1_native_point_transfer_20261228/sources.json"
BASE_ID = "c27629469ed58e25752cffc1d1452d775cbb49beac84799512fd4d717c0ca09c"
GOT_ID = "a824e79d003c31c7e7e6d97ec9757183b0876c7bc9c8a6e47626d1837449c2cd"
DAG_ID = "2919ed7edb588afb8eb3814c141450623a635c78705b1c9c87efe1663d5edde0"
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


def tree(rev):
    result = {}
    for line in git("ls-tree", "-rz", rev, "--", "n1/research", "lean").split(b"\0"):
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


def inputs():
    old, replay = historical()
    pinned(dump(manifest(old)), GOT_ID, "GapOfTheory dependency graph")
    d = tree(DAG)
    tsv = pinned((HERE / "dag.tsv").read_bytes(),
                 "60a01fe9bd50462868342e53639711e762532f8f3b66827b576e57af16e37e8b",
                 "lattice module paths")
    paths = dict(row.split("\t") for row in tsv.decode().splitlines())
    data = blobs(d, paths.values())
    new = {n: (DAG, p, d[p], data[p]) for n, p in paths.items()}
    check(len(new) == 235 and not old.keys() & new.keys(), "module overlap")
    pinned(dump(manifest(new)), DAG_ID, "lattice proof dependency graph")
    both = {**old, **new}
    meta = manifest(both)
    pinned(dump(meta), BASE_ID, "input manifest")
    check(set(TopologicalSorter(meta["graph"]).static_order()) == both.keys(), "missing import")
    print(f"Inputs verified for {len(old)} historical and {len(new)} lattice modules, {BASE_ID}",
          flush=True)
    return {n: v[3] for n, v in both.items()}, meta, set(old), replay


if __name__ == "__main__":
    inputs()
