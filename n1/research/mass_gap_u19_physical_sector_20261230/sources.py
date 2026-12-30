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
ENTRY = "PhysicalSector.Root"
DAG = "9d44747d701ecd9e0d1e22fff45948675e013901"
ORDERED = "14a9c875ca5ae21d34778872cf31dc1d2c2811c9"
PATHS = "d6cf4f087258fa8b6f82b44850921fdad7f0d9555ecb25c4eccff279e2a941af"
INPUTS = "9e64c1283047a8fec417928fedda0c79d502ab8771ab7d5cccddd6c3644890ca"
MANIFEST = "0a11d2af2663fde6b0ecaf3e469c798c3cf1ef46ea75dfc111e65bb20a157be9"
SHIM = "XuGap.CellsLeafInput"


def dependencies():
    mapping, driver = C["historical"]()
    pinned(dump(C["manifest"](mapping)), C["GOT_ID"], "historical closure")
    tsv = pinned((HERE / "imports.tsv").read_bytes(), PATHS, "lattice paths")
    rows = [line.split("\t") for line in tsv.decode().splitlines()]
    check(Counter(rev for _, rev, _ in rows) == {DAG: 1212, ORDERED: 25}, "source counts")
    for rev in (DAG, ORDERED):
        tree = C["tree"](rev)
        paths = {n: p for n, r, p in rows if r == rev}
        bodies = C["blobs"](tree, paths.values())
        for n, p in paths.items():
            check(n not in mapping, "duplicate " + n)
            mapping[n] = (rev, p, tree[p], bodies[p])
    check(len(mapping) == 3344, "input count")
    shim = (HERE / "Shims/CellsLeafInput.lean").read_bytes()
    check(shim == b"import LatticeDag.Bounds\n" and SHIM not in mapping, "cell import")
    mapping[SHIM] = ("import-only", "Shims/CellsLeafInput.lean", "import-only", shim)
    meta = C["manifest"](mapping)
    pinned(dump(meta), INPUTS, "input manifest")
    print("External inputs", len(mapping), digest(dump(meta)), flush=True)
    return {n: v[-1] for n, v in mapping.items()}, meta, driver


def client(texts, meta):
    attributes = {"[local instance] sphere_compact", "[local instance] angularHilbert_finite",
                  "[local instance] poleAngles_compact", "[-instance] SchwartzKernel.instMeasurableSpacePts"}
    queries = {}
    for f in sorted(HERE.glob("*.lean")):
        key = "PhysicalSector." + f.stem
        check(re.fullmatch(r"[A-Z][A-Za-z0-9]*", f.stem) and key not in texts, key)
        data = f.read_bytes()
        plain = re.sub(r"/-.*?-/|--[^\n]*", "", data.decode(), flags=re.S)
        check(not V["BANNED"].search(plain), key + " contains a disallowed token")
        check(re.findall(r"^namespace (.*)", plain, re.M) == ["PhysicalSector"], key + " namespace")
        for opt in re.findall(r"set_option ([^\n]+)", plain):
            check(re.fullmatch(r"(maxHeartbeats|maxRecDepth) [0-9]+ in", opt), key + " option")
        check(set(re.findall(r"attribute ([^\n]+)", plain)) <= attributes, key + " attributes")
        names = re.findall(r"^#print axioms (\S+)$", plain, re.M)
        check(names and names == ["PhysicalSector." + n for n in V["DECL"].findall(plain)],
              key + " declarations and queries")
        queries[key] = names
        texts[key] = data
        meta["sources"][key] = [f.name, digest(data)]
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
