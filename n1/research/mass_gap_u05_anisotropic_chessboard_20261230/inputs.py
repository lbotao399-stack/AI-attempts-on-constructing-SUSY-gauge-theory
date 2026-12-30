"""Reconstruct the three immutable Lean import closures from local Git objects."""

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
BASE_ID = "e5254f0476358ec47a77ce97159036a4a76b1db5c7ea053e5786488be800590c"
GOT_ID = "a824e79d003c31c7e7e6d97ec9757183b0876c7bc9c8a6e47626d1837449c2cd"
LIFT = "4a2f75e998af1818dc1276888340c5335659de5f"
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
    tsv = pinned((HERE / "inputs.tsv").read_bytes(),
                 "202d7fb777dea9acd3873d25cd10fa7cbc301bf803946ba8fc9bb1245a23273e",
                 "lattice and mass-transfer module paths")
    paths = dict(row.split("\t") for row in tsv.decode().splitlines())
    check(len(paths) == 115, "module count")
    all_inputs = dict(old)
    for rev, count in [(DAG, 98), (LIFT, 17)]:
        part = {n: p for n, p in paths.items() if n.startswith("MassLift.") == (rev == LIFT)}
        listing = tree(rev)
        data = blobs(listing, part.values())
        check(len(part) == count and not (part.keys() & all_inputs.keys()), "input overlap")
        for n, p in part.items():
            all_inputs[n] = rev, p, listing[p], data[p]
    meta = manifest(all_inputs)
    pinned(dump(meta), BASE_ID, "input manifest")
    check(set(TopologicalSorter(meta["graph"]).static_order()) == all_inputs.keys(), "missing import")
    print(f"Inputs verified for {len(old)} historical and {len(paths)} further modules, {BASE_ID}",
          flush=True)
    return {n: v[3] for n, v in all_inputs.items()}, meta, set(old), replay


if __name__ == "__main__":
    inputs()


# Compatibility with the proposed text freeze in #1952. The new ScalarCentred
# controls a ball at any center subject to an interior margin. Specialize at
# zero with margin one once the period contains this fixed ball.
FREEZE = "f2a6505bd4ee47169aef65065b71b7b65e9405b0"
BALL = """by
    intro V
    obtain ⟨r, z⟩ := h _ (hG _ V.property)
    obtain ⟨C, a⟩ := z ρ 1 zero_lt_one
    refine ⟨C, r, ?_⟩
    filter_upwards [a, tr.side_lim.eventually_gt_atTop (2 * (ρ + 1))] with i hi hs
    filter_upwards [hi] with N hn f hf b
    refine hn 0 f hf ?_ b
    intro p hp x hx μ
    obtain rfl := List.mem_singleton.mp hp
    have hρ : ‖x‖ ≤ ρ := by simpa using hf hx
    have hμ := PiLp.norm_apply_le x μ
    rw [Real.norm_eq_abs] at hμ
    exact hμ.trans (by linarith)"""


def frozen_inputs():
    old, original, got, replay = inputs()
    index = tree(FREEZE)
    paths = {n: rec[1] for n, rec in original["sources"].items() if rec[0] == DAG}
    raw = blobs(index, paths.values())
    out = dict(old)
    base = dict(original["sources"])
    changed = set()
    for name, p in paths.items():
        out[name] = raw[p]
        base[name] = [FREEZE, p, index[p], digest(raw[p])]
        if out[name] != old[name]:
            changed.add(name)
    check(changed == {"LatticeDag." + k for k in ("FieldNodes", "Chessboard", "Scalar", "Bounds")},
          "unexpected changes across DAG revisions")
    for name in changed - {"LatticeDag.Scalar"}:
        def without_docs(data):
            return re.sub(rb"/-[!-].*?-/", b"", data, flags=re.S)
        check(without_docs(old[name]) == without_docs(out[name]), "changed code " + name)
    marker = b"fun V => h _ (hG _ V.property) \xcf\x81"
    n = "MassLift.Change"
    check(old[n].count(marker) == 1, "Change.bounded adaptation")
    out[n] = old[n].replace(marker, BALL.encode())
    base[n] = [*base[n], "fixed ball at the origin, inputs.py BALL", digest(out[n])]
    meta = {"sources": base, "graph": {k: project_imports(v) for k, v in out.items()}}
    check(meta["graph"] == original["graph"], "different imports")
    pinned(dump(meta), "a78be2435dd2479f613d19e22e629b7e0b8a3817e58e835bef456ed4de4c73d9", "freeze manifest")
    print(f"Text freeze {FREEZE}, manifest {digest(dump(meta))}", flush=True)
    return out, meta, got, replay
