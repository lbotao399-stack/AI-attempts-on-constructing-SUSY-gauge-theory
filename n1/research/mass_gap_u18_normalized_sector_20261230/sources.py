"""Bind the historical GoT tree, the current lattice tree and the local sources."""

from collections import Counter
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
TOOLS = HERE.parent / "mass_gap_d01_residual_plus_transfer_20261230"
for name, pin in (
    ("inputs.py", "0b58bb553fb04fbdec6d89e04ff7a5f617b3cf72952e7e47731c5ef54e955e46"),
    ("verify.py", "2adace6cf23db05864c7c20a8c2155f40522fddbcc290bd2c16abbd632d2355e"),
):
    if sha256((TOOLS / name).read_bytes()).hexdigest() != pin:
        raise SystemExit("FAIL changed verification helper " + name)
V = runpy.run_path(str(TOOLS / "verify.py"))
C = V["CAT"]
check, digest, dump, pinned = [C[k] for k in ("check", "digest", "dump", "pinned")]
ENTRY = "PhysicalSector.OriginalFinal"
DAG = "ae9738e033f6df933e56fa13410d90651351d0de"
PARENT = "n1/research/mass_gap_u19_physical_sector_20261230/"
WEAKER = "n1/research/lattice_gap_open_20261230/LatticeOpen/Weaker.lean"
PATHS = "7790df58b47e6ff38472057059f82967cab4fdb93428d7bc0c373035437a1304"
INPUTS = "57c7bd9613ed247d03d71a571cace8c092f7dac6038b782929c47ea12b2b4ac5"
MANIFEST = "0130b2b69e75f7afd971e84ea21c0cffe3a2433fea4fa2010dd23f77a3f3d1eb"
SHIM = "XuGap.CellsLeafInput"


def dependencies():
    mapping, driver = C["historical"]()
    pinned(dump(C["manifest"](mapping)), C["GOT_ID"], "historical closure")
    tsv = pinned((HERE / "imports.tsv").read_bytes(), PATHS, "lattice paths")
    rows = [line.split("\t") for line in tsv.decode().splitlines()]
    check(Counter(rev for _, rev, _ in rows) == {DAG: 1279}, "source counts")
    tree = C["tree"](DAG)
    paths = {n: p for n, r, p in rows if r == DAG}
    bodies = C["blobs"](tree, paths.values())
    for n, p in paths.items():
        check(n not in mapping, "duplicate " + n)
        mapping[n] = (DAG, p, tree[p], bodies[p])
    check(len(mapping) == 3386, "input count")
    shim = C["blobs"](tree, [PARENT + "Shims/CellsLeafInput.lean"])[PARENT + "Shims/CellsLeafInput.lean"]
    check(shim == b"import LatticeDag.Bounds\n" and SHIM not in mapping, "cell import")
    mapping[SHIM] = ("import-only", PARENT + "Shims/CellsLeafInput.lean", "import-only", shim)
    meta = C["manifest"](mapping)
    pinned(dump(meta), INPUTS, "input manifest")
    print("External inputs", len(mapping), digest(dump(meta)), flush=True)
    return {n: v[-1] for n, v in mapping.items()}, meta, driver


def client(texts, meta):
    tree = C["tree"](DAG)
    old = {Path(p).name: p for p in tree if p.startswith(PARENT) and
           p.endswith(".lean") and "/" not in p[len(PARENT):]}
    local = {p.name: p.read_bytes() for p in HERE.glob("*.lean")}
    check(set(HERE.rglob("*.lean")) == {HERE / f for f in local}, "extra Lean source")
    check(len(old) == 66 and set(old) & set(local) == {
        "Application.lean", "Closed.lean", "Construction.lean", "Exact.lean",
        "Physical.lean", "Rank.lean"}, "unexpected replacements")
    bodies = C["blobs"](tree, [*old.values(), WEAKER])
    # LatticeOpen.Weaker imports PhysicalSector.Shift. Rebuild this pinned external
    # module after the prerequisite clients, even with --input-objects.
    key = "LatticeOpen.Weaker"
    check(key not in texts, key)
    texts[key] = bodies[WEAKER]
    meta["sources"][key] = [DAG, WEAKER, tree[WEAKER], digest(texts[key])]
    meta["graph"][key] = C["project_imports"](texts[key])
    attributes = {"[local instance] sphere_compact", "[local instance] angularHilbert_finite",
                  "[local instance] poleAngles_compact", "[-instance] SchwartzKernel.instMeasurableSpacePts"}
    queries = {}
    for name in sorted(set(old) | set(local)):
        f = Path(name)
        key = "PhysicalSector." + f.stem
        check(re.fullmatch(r"[A-Z][A-Za-z0-9]*", f.stem) and key not in texts, key)
        if name in local:
            data = local[name]
            check(name not in old or data != bodies[old[name]], "duplicate " + key)
            origin = [name, digest(data)]
        else:
            path = old[name]
            data = bodies[path]
            origin = [DAG, path, tree[path], digest(data)]
        plain = re.sub(r"/-.*?-/|--[^\n]*", "", data.decode(), flags=re.S)
        check(not V["BANNED"].search(plain), key + " contains a disallowed token")
        check(re.findall(r"^namespace (.*)", plain, re.M) == ["PhysicalSector"], key + " namespace")
        for opt in re.findall(r"set_option ([^\n]+)", plain):
            check(re.fullmatch(r"(maxHeartbeats|maxRecDepth|synthInstance\.maxHeartbeats) [0-9]+ in", opt), key + " option")
        check(set(re.findall(r"attribute ([^\n]+)", plain)) <= attributes, key + " attributes")
        names = re.findall(r"^#print axioms (\S+)$", plain, re.M)
        check(names and names == ["PhysicalSector." + n for n in V["DECL"].findall(plain)],
              key + " declarations and queries")
        queries[key] = names
        texts[key] = data
        meta["sources"][key] = origin
        meta["graph"][key] = C["project_imports"](data)
    order = list(TopologicalSorter(meta["graph"]).static_order())
    seen = {ENTRY}
    for n in reversed(order):
        if n in seen:
            check(n in texts, "unknown import " + n)
            seen.update(meta["graph"][n])
    check(seen == set(texts), f"unreachable modules {set(texts) - seen}")
    names = sum(queries.values(), [])
    check(len(names) == len(set(names)), "duplicate client declaration")
    meta["queries"] = queries
    pinned(dump(meta), MANIFEST, "client manifest")
    print(f"Client {len(queries)} modules, {len(names)} roots, manifest {digest(dump(meta))}",
          flush=True)
    return queries


if __name__ == "__main__":
    data, manifest, _ = dependencies()
    client(data, manifest)
