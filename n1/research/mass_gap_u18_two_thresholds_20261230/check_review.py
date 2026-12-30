"""Reproduce the historical source comparisons behind REVIEW.md.

No proof checking. Use verify.py for compilation. No working-tree source
is used as evidence for the earlier statement or for the leaf decomposition.
"""

from graphlib import TopologicalSorter
import importlib.util
import json
from pathlib import Path
import re
import sys
import tempfile

sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("sectors", Path(__file__).with_name("verify.py"))
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)
BASE = "7f6be277e33ee97bc4044e75f3d3d85a4ac56544"
NODES = """Compactness Disintegration SectorExpansion SectorContinuation
VacuumNonzero UniformBounds Tie NullFields FieldOperators VacuumEnergyZero GradedLocality
LorentzRestored Supercharges CurrentMultiplet AnomalyNonzero StressTranslates Curl
RotationsOnCohomology Expansion Ring XiNonzero FieldsInSectors""".split()


def same_at(first, second, paths):
    diff = v.git("diff", "--no-ext-diff", "--name-only", first, second, "--", *paths)
    v.ensure(not diff, "changed inputs\n" + diff.decode())


def compare(base):
    """The same statement, U01 and source list at both review commits and on merged main."""
    st = [v.RESEARCH / p for p in (base / v.ST / "Map/modules.txt").read_text().split()]
    dag = [v.RESEARCH / p for p in (base / v.DAG / "modules.txt").read_text().split()]
    v.ensure((len(st), len(dag), len(set(st + dag))) == (170, 118, 288), "source lists")
    same_at(v.SREF, v.DREF, [v.ST, v.U01, v.GOT, *st])
    same_at(v.DREF, BASE, [v.ST, v.U01, v.GOT, v.DAG, *st, *dag])
    # It is the later source lock that differs, not the Lean sources of GoT.
    old = v.git("show", f"{v.GREF}:{v.LOCK}")
    new = v.git("show", f"{BASE}:{v.LOCK}")
    v.ensure(old != new, "unexpected upstream lock")
    print("PASS statement, U01 and 170 imports at both pins. DAG plus 118 imports at merge.")


def universe(base, statement):
    """Reproduce the file list in the pinned statement and DAG verifiers."""
    new, reports = v.more(base, ({}, []))
    files = {}

    def add(name, p):
        v.ensure(name not in files and p.is_file(), f"duplicate or missing {name}")
        files[name] = p

    for p in (base / v.U01).glob("*.lean"):
        add("XuGap." + p.stem, p)
    here = base / v.ST
    for p in (here / "LatticeGap").rglob("*.lean"):
        add(".".join(p.relative_to(here).with_suffix("").parts), p)
    for x in (here / "Map/modules.txt").read_text().split():
        add(("CommonRing." if "/CommonRing/" in x else "XuGap.") + Path(x).stem, here.parent / x)
    for p in (here / "Map").glob("*.lean"):
        add("Map." + p.stem, p)
    for name, p in new.items():
        add(name, p)
    reports += ["LatticeGap." + t for t in statement.THEOREMS]
    reports += [t if t.startswith("LatticeGap.") else "LatticeMap." + t for t in statement.MAP]
    v.ensure(len(files) == 376 and len(reports) == len(set(reports)) == 126, "application roster")
    v.ensure({"LatticeGap.final_of_nodes", "LatticeGap.finalNonfree_of_nodes",
              "LatticeGap.final_of_existence", "LatticeMap.vacuumNonzero", "LatticeDag.compactness",
              "LatticeDag.final_of_leaves", "LatticeDag.final_of_family"} <= set(reports), "reports")
    return files


def dependencies(got, files):
    """Find dangling edges and changed shadows in the two project import lists."""
    texts, deps = got.sources()
    v.ensure(len(texts) == 2107, "GoT module count")
    shared = set(files) & set(texts)
    for n, p in files.items():
        data = p.read_bytes()
        if n in shared:
            v.ensure(data == texts[n], f"different texts for {n}")
        texts[n] = data
        imports = re.findall(r"^import (\S+)", data.decode(), re.M)
        deps[n] = [x for x in imports if x.split(".")[0] not in got.EXTERNAL]
    missing = set().union(*map(set, deps.values())) - set(texts)
    v.ensure(not missing, f"missing imports {sorted(missing)}")
    list(TopologicalSorter(deps).static_order())
    reached, todo = set(), ["LatticeDag.Root"]
    while todo:
        n = todo.pop()
        if n not in reached:
            reached.add(n)
            todo.extend(deps[n])
    v.ensure({"LatticeGap.Final", "GapOfTheory", "LatticeGap.Root", "Map.VacuumNonzero",
              "XuGap.ActualFiniteSU2OverlapU01", "WardProof.Goal", "WardLib.Glue",
              "XuGap.ContinuumGap"} <= reached, "expected roots")
    print(f"PASS 2107 GoT and 376 application modules, {len(shared)} shared with identical bytes.")
    print(f"PASS {len(reached)} project modules reachable by source imports from LatticeDag.Root.")
    calls = {n for n, src in texts.items() if re.search(rb"\bgap_from_continuum\b", src)}
    v.ensure(calls == {"XuGap.ContinuumGap"}, f"check registry references {sorted(calls)}")
    v.ensure(b"GlueLemma.gap_of_spacelike_tensors" in texts["WardProof.Goal"] and
             b"exact gap_of_current_circles" in texts["WardLib.Glue"], "native call site")
    return texts


def contracts(got, texts):
    code = {n: got.code(n, texts[n].decode()) for n in (
        "LatticeGap.Root", "LatticeGap.Final", "LatticeGap.Limit", "LatticeDag.Root")}
    final = code["LatticeGap.Final"]
    good = final.split("structure Good (T : Theory) : Prop where")[1].split("def Final : Prop")[0]
    v.ensure(re.findall(r"^  (\w+) :", good, re.M) ==
             ["wightman", "no_number", "scale", "charges", "gap"], "Good fields")
    lim = code["LatticeGap.Limit"].split("structure IsLatticeLimit")[1].split("end LatticeGap")[0]
    v.ensure(re.findall(r"^  (\w+) :", lim, re.M) ==
             ["converges", "continues", "onto", "dim", "star", "bounded", "null"], "limit fields")
    root = code["LatticeGap.Root"].split("theorem final_of_nodes (P : Programme)")[1]
    signature = root.split(": Final :=")[0]
    nodes = re.findall(r"\(\w+ : (?:P\.)?(\w+)\)", signature)
    v.ensure(nodes == NODES, "unexpected node interface")
    v.ensure("gapOfTheory (v.T l) hl.1" in final and
             "final_of_existence (existence_of_nodes" in root, "composition")
    dag = code["LatticeDag.Root"]
    v.ensure("theorem final_of_family" in dag and "ProgrammePart P E D X n" in dag, "family")
    record = json.loads(v.git("show", f"{BASE}:{v.FORMAL}/evidence.json"))
    v.ensure(record["completion"] is None and record["evidence"]["H1"][1] ==
             "XuGap.MultipletChart.gap_from_continuum", "official gate at review input")
    print("PASS 7 limit and 5 Good fields, 22 node names and 126 listed application reports.")
    print("PASS distinguished native call and registered H1 name. Source review only.")


def main():
    with tempfile.TemporaryDirectory() as tmp:
        h1, base = Path(tmp) / "h1", Path(tmp) / "base"
        v.stage(h1, base)
        compare(base)
        got = v.module("historical", h1 / v.GOT / "verify.py")
        statement = v.module("statement", base / v.ST / "verify.py")
        files = universe(base, statement)
        contracts(got, dependencies(got, files))


if __name__ == "__main__":
    main()
