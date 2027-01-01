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
DAG = "054078e2c41532315882e23cc7970c1adfa3d2df"
WORDS = "61cb896036dc4bf800dbfd3b94af4d2514f6ebe3"
WORD_DIR = "n1/research/mass_gap_u05_paired_words_20261230/"
GO_DIR = "n1/research/gap_of_theory_20261227/"
GO_LOCK = "n1/research/mass_gap_h1_native_point_transfer_20261228/sources.json"
PAIRED_ID = "b2d4f0682f14b3b740f3648eaf599b24c73b25bc8f4571de78c3f70f3191ef68"
PREV_ID = "79c3c1438a8df51495896919f8fe700d766b8dc498eab373fd2edc6724442073"
GOT_ID = "a824e79d003c31c7e7e6d97ec9757183b0876c7bc9c8a6e47626d1837449c2cd"
HEAT = "39b8562e7aaa14ac21052aa72b9b11e294335342"
HEAT_ID = "e7842e75eabe7224790139525cafbb5db2ec98848751a741119c44b53532aa74"
THERMAL_ID = "de18bebba314e80bf2b341021b063ba48a968b9b73dd746c69e31ecc3a56464e"
EDGE = "a6395d090b0d0984f7f6d9e94d80758098b960ae"
EDGE_ID = "e2fc0ab16c992b4d50dd45cfa256673e3557dbbdecfb4f5e3620575f3c85dea9"
DISK = "e8d73b1da0aa9fa9d47e86cecc6d08b7158619db"
DISK_ID = "c529c486e6d54519588242e7476cf3860117afc87d0c06e2e872bfebf1f6c6dc"
VOLUME = "2886449102056230cd950adcd0401be041eb553e"
VOLUME_ID = "db6af43905396397a1dd5e1d96e5ce80a3da6627c10fb83185490f369802c8c2"
MASS = "faec351a6d669aa8851f7d5b4559699ab68f4d40"
MASS_ID = "313fef14f367865f0845680aa696e0dcf25d4122dceabf5d6ee3b8e6430d9455"
TIME = "d12a178d66ca474d71ad8514ad8ad22c77859fc5"
TIME_ID = "072326bdd252a4fe0f8b8351648870b58393c89ac1d2da1106530ed95fd2f5f7"
TIME_INPUT_ID = "7664c9af9fd234a458bebd082b74e8f4a594b2a1a23e3473253a4fe6327def8a"
BASE_ID = "3ed070d365edabe5a2869bab178adce6cfedbaf2b1c7336edb5d2e83f47c5bb4"
MASS_INPUT_ID = "98164cc3c78f02a4f2b860acf5b43fadc8a7115a41d270470373b3c39277dafe"
VOLUME_INPUT_ID = "f8eaa851a9e6b11ae5f1134199a254d1f9ac1ed75703ba92312dfcfa7ab67df8"
DISK_INPUT_ID = "8187e343fa367b8fa7ca5a2af39734d848b625b3ebd1fd6cec22104ef3e30174"
BOUNDARY_ID = "09f33746fd81113d88fd4ee56ba7151cc17ae8d13404f1e63c762875db28eb45"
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


LIFT = "bb35759c61acccba1d2500a46009ee6d6c8adcca"
STRIP = "32b080842470a15bed73391cfe0aca426f656ee5"
AUX_ID = "9984206c3d7f27477734558b71a522b73521bba1061e95118a29ef779f3b6f49"
ENTRIES = ["MassLift.Recenter", "StripBound.Operator", "LatticeMove.Seam",
           "LatticeDag.Ordered.Root", "LatticeDag.Energy.Flux"]

# This is the specialization to the fixed ball from the frozen StripBound build.
# As in that build, the scalar control is applied with center zero and margin one.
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


def supplements(available):
    parts = {}
    for rev, family, directory in [
        (LIFT, "MassLift", ""), (STRIP, "StripBound", ""),
        (DAG, "LatticeDag", "n1/research/lattice_gap_dag_20261229/LatticeDag/"),
        (DAG, "LatticeMove", "n1/research/lattice_moves_20261230/LatticeMove/"),
    ]:
        listing = tree(rev, (directory,) if directory else ())
        paths = {family + "." + p[len(directory):-5].replace("/", "."): p
                 for p in listing if p.startswith(directory) and p.endswith(".lean")}
        data = blobs(listing, paths.values())
        check(not parts.keys() & paths.keys(), "supplement names")
        for name, p in paths.items():
            parts[name] = rev, p, listing[p], data[p]
    todo, extra = list(ENTRIES), {}
    while todo:
        n = todo.pop()
        if n in available or n in extra:
            continue
        check(n in parts, "missing dependency " + n)
        rev, p, oid, raw = parts[n]
        if n == "MassLift.Change":
            marker = "fun V => h _ (hG _ V.property) ρ".encode()
            check(raw.count(marker) == 1, "unexpected scalar control")
            raw = raw.replace(marker, BALL.encode())
        extra[n] = rev, p, oid, raw
        todo += project_imports(raw)
    check(len(extra) == 112 and "MassLift.Change" in extra, "supplement closure")
    # Each row has the pinned input's object ID and the hash of the compiled source.
    pinned(dump(manifest(extra)), AUX_ID, "supplement inventory")
    return extra


def inputs():
    old, replay = historical()
    pinned(dump(manifest(old)), GOT_ID, "GapOfTheory dependency graph")
    w = tree(WORDS)
    index = WORD_DIR + "inputs.tsv"
    tsv = pinned(blobs(w, [index])[index],
                 "0eb50941d21b740fede8901e9a4788d7455b77f01e00d78482bdfe42f3614ae5",
                 "paired word input paths")
    paths = dict(row.split("\t") for row in tsv.decode().splitlines())
    check(len(paths) == 408 and not (old.keys() & paths.keys()), "input inventory")
    listing = tree(DAG)
    data = blobs(listing, paths.values())
    all_inputs = dict(old)
    for n, p in paths.items():
        all_inputs[n] = DAG, p, listing[p], data[p]
    pinned(dump(manifest(all_inputs)), PREV_ID, "input graph for paired words")
    pairs = {"PairedWords." + p[len(WORD_DIR):-5]: p for p in w
             if p.startswith(WORD_DIR) and p.endswith(".lean")}
    check(len(pairs) == 222 and not (pairs.keys() & all_inputs.keys()), "paired closure")
    word_data = blobs(w, pairs.values())
    for n, p in pairs.items():
        all_inputs[n] = WORDS, p, w[p], word_data[p]
    meta = manifest(all_inputs)
    check(set(TopologicalSorter(meta["graph"]).static_order()) == all_inputs.keys(), "missing import")
    pending = ["PairedWords.Result"]
    reached = set()
    while pending:
        n = pending.pop()
        if n in reached:
            continue
        reached.add(n)
        pending.extend(meta["graph"][n])
    print("Reachable", len(reached), "sources", flush=True)
    check(all_inputs.keys() == reached, "unused inputs")
    pinned(dump(meta), PAIRED_ID, "input manifest")
    print(f"Inputs verified for {len(old)} historical and {len(paths)} + {len(pairs)} further modules, {PAIRED_ID}",
          flush=True)
    # HEAT is the immutable directory tree of the heat result. No special
    # branch history is required if this exact directory has been integrated.
    h = tree(HEAT, ())
    extra = {"ThermalWords." + p[:-5]: p for p in h if p.endswith(".lean")}
    check(len(extra) == 160 and not (extra.keys() & all_inputs.keys()), "heat modules")
    heat = blobs(h, extra.values())
    meta["queries"] = {}
    for n, p in extra.items():
        body = heat[p]
        meta["graph"][n] = project_imports(body)
        meta["sources"][n] = [p, digest(body)]
        meta["queries"][n] = re.findall(r"^#print axioms (\S+)$", body.decode(), re.M)
        all_inputs[n] = HEAT, p, h[p], body
    pinned(dump(meta), HEAT_ID, "thermal project manifest")
    meta = manifest(all_inputs)
    ordered = list(TopologicalSorter(meta["graph"]).static_order())
    reach = {"ThermalWords.Result"}
    for n in reversed(ordered):
        if n in reach:
            reach.update(meta["graph"][n])
    check(set(ordered) == reach == all_inputs.keys(), "heat dependency graph")
    pinned(dump(meta), THERMAL_ID, "heat input graph")
    print(f"Inputs verified for {len(all_inputs)} modules, {THERMAL_ID}", flush=True)
    h = tree(EDGE, ())
    extra = {"BoundaryWords." + p[:-5]: p for p in h if p.endswith(".lean")}
    check(len(extra) == 200 and not (extra.keys() & all_inputs.keys()), "boundary modules")
    boundary = blobs(h, extra.values())
    meta["queries"] = {}
    for n, p in extra.items():
        body = boundary[p]
        meta["graph"][n] = project_imports(body)
        meta["sources"][n] = [p, digest(body)]
        meta["queries"][n] = re.findall(r"^#print axioms (\S+)$", body.decode(), re.M)
        all_inputs[n] = EDGE, p, h[p], body
    pinned(dump(meta), EDGE_ID, "boundary project manifest")
    meta = manifest(all_inputs)
    ordered = list(TopologicalSorter(meta["graph"]).static_order())
    reach = {"BoundaryWords.Result"}
    for n in reversed(ordered):
        if n in reach:
            reach.update(meta["graph"][n])
    check(set(ordered) == reach == all_inputs.keys(), "boundary dependency graph")
    pinned(dump(meta), BOUNDARY_ID, "boundary input graph")
    print(f"Inputs verified for {len(all_inputs)} modules, {BOUNDARY_ID}", flush=True)
    h = tree(DISK, ())
    extra = {"SeaDisk." + p[:-5]: p for p in h if p.endswith(".lean")}
    check(len(extra) == 127 and not (extra.keys() & all_inputs.keys()), "disk modules")
    disk = blobs(h, extra.values())
    meta["queries"] = {}
    for n, p in extra.items():
        body = disk[p]
        meta["graph"][n] = project_imports(body)
        meta["sources"][n] = [p, digest(body)]
        meta["queries"][n] = re.findall(r"^#print axioms (\S+)$", body.decode(), re.M)
        all_inputs[n] = DISK, p, h[p], body
    pinned(dump(meta), DISK_ID, "disk project manifest")
    meta = manifest(all_inputs)
    ordered = list(TopologicalSorter(meta["graph"]).static_order())
    reach = {"SeaDisk.Result"}
    for n in reversed(ordered):
        if n in reach:
            reach.update(meta["graph"][n])
    check(set(ordered) == reach == all_inputs.keys(), "disk dependency graph")
    pinned(dump(meta), DISK_INPUT_ID, "disk input graph")
    print(f"Inputs verified for {len(all_inputs)} modules, {DISK_INPUT_ID}", flush=True)
    h = tree(VOLUME, ())
    extra = {"LinkVolume." + p[:-5]: p for p in h if p.endswith(".lean")}
    check(len(extra) == 66 and not (extra.keys() & all_inputs.keys()), "volume modules")
    volume = blobs(h, extra.values())
    meta["queries"] = {}
    for n, p in extra.items():
        body = volume[p]
        meta["graph"][n] = project_imports(body)
        meta["sources"][n] = [p, digest(body)]
        meta["queries"][n] = re.findall(r"^#print axioms (\S+)$", body.decode(), re.M)
        all_inputs[n] = VOLUME, p, h[p], body
    pinned(dump(meta), VOLUME_ID, "volume project manifest")
    meta = manifest(all_inputs)
    ordered = list(TopologicalSorter(meta["graph"]).static_order())
    reach = {"LinkVolume.Result"}
    for n in reversed(ordered):
        if n in reach:
            reach.update(meta["graph"][n])
    check(set(ordered) == reach == all_inputs.keys(), "volume dependency graph")
    pinned(dump(meta), VOLUME_INPUT_ID, "volume input graph")
    print(f"Inputs verified for {len(all_inputs)} modules, {VOLUME_INPUT_ID}", flush=True)
    h = tree(MASS, ())
    extra = {"MassBridge." + p[:-5]: p for p in h if p.endswith(".lean")}
    check(len(extra) == 84 and not (extra.keys() & all_inputs.keys()), "mass modules")
    mass = blobs(h, extra.values())
    meta["queries"] = {}
    for n, p in extra.items():
        body = mass[p]
        meta["graph"][n] = project_imports(body)
        meta["sources"][n] = [p, digest(body)]
        meta["queries"][n] = re.findall(r"^#print axioms (\S+)$", body.decode(), re.M)
        all_inputs[n] = MASS, p, h[p], body
    pinned(dump(meta), MASS_ID, "mass project manifest")
    meta = manifest(all_inputs)
    ordered = list(TopologicalSorter(meta["graph"]).static_order())
    reach = {"MassBridge.Result"}
    for n in reversed(ordered):
        if n in reach:
            reach.update(meta["graph"][n])
    check(set(ordered) == reach == all_inputs.keys(), "mass dependency graph")
    pinned(dump(meta), MASS_INPUT_ID, "mass input graph")
    print(f"Inputs verified for {len(all_inputs)} modules, {MASS_INPUT_ID}", flush=True)
    h = tree(TIME, ())
    extra = {"TimeForms." + p[:-5]: p for p in h if p.endswith(".lean")}
    check(len(extra) == 60 and not (extra.keys() & all_inputs.keys()), "time modules")
    time = blobs(h, extra.values())
    meta["queries"] = {}
    for n, p in extra.items():
        body = time[p]
        meta["graph"][n] = project_imports(body)
        meta["sources"][n] = [p, digest(body)]
        meta["queries"][n] = re.findall(r"^#print axioms (\S+)$", body.decode(), re.M)
        all_inputs[n] = TIME, p, h[p], body
    pinned(dump(meta), TIME_ID, "time project manifest")
    meta = manifest(all_inputs)
    ordered = list(TopologicalSorter(meta["graph"]).static_order())
    reach = {"TimeForms.Result"}
    for n in reversed(ordered):
        if n in reach:
            reach.update(meta["graph"][n])
    check(set(ordered) == reach == all_inputs.keys(), "time dependency graph")
    pinned(dump(meta), TIME_INPUT_ID, "time input graph")
    print(f"Inputs verified for {len(all_inputs)} modules, {TIME_INPUT_ID}", flush=True)
    all_inputs.update(supplements(all_inputs))
    meta = manifest(all_inputs)
    ordered = list(TopologicalSorter(meta["graph"]).static_order())
    reach = {"TimeForms.Result", *ENTRIES}
    for n in reversed(ordered):
        if n in reach:
            reach.update(meta["graph"][n])
    check(set(ordered) == reach == all_inputs.keys(), "combined dependency graph")
    pinned(dump(meta), BASE_ID, "combined input graph")
    print(f"Inputs verified for {len(all_inputs)} modules, {BASE_ID}", flush=True)
    return {n: v[3] for n, v in all_inputs.items()}, meta, set(old), replay


if __name__ == "__main__":
    inputs()
