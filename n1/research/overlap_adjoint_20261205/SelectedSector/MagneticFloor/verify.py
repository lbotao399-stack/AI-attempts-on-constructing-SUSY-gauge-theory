#!/usr/bin/env python3
"""Check the magnetic partition, winding comparison and physical selection."""
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
import argparse
import importlib.util
import re
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
INPUT = "3910d986931539bc9ea4bc5a33de6fe415c0ae70"
TABLE = "db938bd3b97f80029588376d6f30e116330452b171bb842f8e3f0676e80ba22b"
IMPORTS = "f569e3cc152e72409179731e163f196ad5fff56fe85a6085272cea1801b99f6b"
LOCAL = "4a7a9815e8836a298bd8fa254ef368293c947e652fd74383019ddf3c1880e0c6"


def checker():
    # Use the same trust-zero build, origin checks and GoT kernel replay as the
    # adjacent packet. Only the entry name and the list of root imports differ.
    source = HERE.parent / "Representatives" / "verify.py"
    if sha256(source.read_bytes()).hexdigest() != "0df8a5bc1cd6877bc477de358b32b8e6d22545f2587ccf5bea3254c88b5d996f":
        raise ValueError("changed build driver")
    spec = importlib.util.spec_from_file_location("magnetic_build", source)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    module.ENTRY = "MagneticFloorCheck"
    module.ROOTS = ("MagneticChoice",)
    return module


def sources(v):
    hist, replay = v.CAT["historical"]()
    v.check(v.digest(v.dump(v.CAT["manifest"](hist))) == v.CAT["GOT_ID"], "GoT manifest")
    texts = {m: row[3] for m, row in hist.items()}
    data = (HERE / "sources.tsv").read_bytes()
    v.check(v.digest(data) == TABLE, "source roster")
    rows = [line.split("\t") for line in data.decode().splitlines()]
    v.check(rows == sorted(rows) and len(rows) == len(dict(rows)), "source order")
    index = v.CAT["tree"](INPUT)
    blobs = v.CAT["blobs"](index, [f for _, f in rows])
    for m, f in rows:
        v.check(m not in texts and (v.ROOT / f).read_bytes() == blobs[f], f)
        texts[m] = blobs[f]
    # Two different files share the basename SpinRead. All original bytes
    # above are checked before qualifying the trace-recovery imports.
    v.check(dict(rows)["SpinRead"].endswith("/MagneticGrid/SpinRead.lean") and
            dict(rows)["SpinTrace.SpinRead"] != dict(rows)["SpinRead"], "spin source identity")
    imp = b"import SpinRead\n"
    for m in ("SpinScalar", "SpinDivide"):
        v.check(texts[m].startswith(imp) and texts[m].count(imp) == 1, m)
        texts[m] = b"import SpinTrace.SpinRead\n" + texts[m][len(imp):]
    ident = v.digest(v.dump({m: v.digest(buf) for m, buf in texts.items()}))
    print("Imported", len(texts), "modules", ident, flush=True)
    v.check(ident == IMPORTS, "upstream sources")
    queries = {}
    for f in sorted(HERE.glob("*.lean")):
        m = "SelectedSector." + f.stem
        v.check(m not in texts and not f.is_symlink() and re.fullmatch(r"[A-Z][A-Za-z0-9]*", f.stem), m)
        texts[m] = f.read_bytes()
        body = re.sub(r"/-.*?-/|--[^\n]*", " ", texts[m].decode(), flags=re.S)
        v.check(not v.VERIFY["BANNED"].search(body), m)
        v.check(re.findall(r"^namespace (.*)", body, re.M) == ["XuGap.SelectedSector"], m)
        v.check(re.findall(r"set_option ([^\n]+)", body) == ["maxHeartbeats 1400000"]
                and "attribute " not in body, m)
        names = ["XuGap.SelectedSector." + x for x in v.CORE["DECL"].findall(body)]
        v.check(names and names == re.findall(r"^#print axioms (\S+)$", body, re.M), "queries " + m)
        queries[m] = names
    ident = v.digest(v.dump({m: [v.digest(texts[m]), q] for m, q in queries.items()}))
    all_names = sum(queries.values(), [])
    print("Local", len(queries), "modules", len(all_names), "reports", ident, flush=True)
    v.check(ident == LOCAL and len(set(all_names)) == len(all_names), "local manifest")
    graph = {m: v.CAT["project_imports"](buf) for m, buf in texts.items()}
    order = list(TopologicalSorter(graph).static_order())
    v.check(set(order) == set(texts) and "GapOfTheory" in texts, "incomplete graph")
    roots = set(graph) - {dep for deps in graph.values() for dep in deps}
    v.check(roots == {"SelectedSector." + m for m in v.ROOTS}, "roots " + str(roots))
    # Finish the independent finite estimates before loading the
    # trajectory. Both subsequences retain their topological order.
    early = set()
    def take(m):
        if m not in early:
            early.add(m)
            for dep in graph[m]:
                take(dep)
    for name in ("FourTurns", "FluxBoxes", "OrderedPair", "WindingReading", "WindIteration"):
        take("SelectedSector." + name)
    order = [m for m in order if m in early] + [m for m in order if m not in early]
    return texts, graph, order, queries, replay


def main():
    v = checker()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, default=v.CORE["PROJECT"])
    parser.add_argument("--mathlib-build", type=Path)
    parser.add_argument("--seed", type=Path, help="private compiled dependencies, never local roots")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--sources-only", action="store_true")
    mode.add_argument("--out", type=Path, help="new private staging directory")
    mode.add_argument("--replay-only", type=Path, help="audit an existing staging directory")
    args = parser.parse_args()
    if args.seed and not args.out:
        parser.error("--seed requires --out")
    texts, graph, order, queries, replay = sources(v)
    if args.sources_only:
        print("PASS source pins, reachability and declaration coverage only")
        return
    lean, libs = v.compiler(args)
    out = (args.out or args.replay_only).resolve()
    if args.out:
        v.build(out, args.seed, lean, libs, texts, graph, order, queries, False)
    v.replay(out, lean, libs, texts, queries, replay)


if __name__ == "__main__":
    main()
