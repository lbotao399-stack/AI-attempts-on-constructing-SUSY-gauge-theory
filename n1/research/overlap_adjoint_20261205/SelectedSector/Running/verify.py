#!/usr/bin/env python3
"""Check the proposed trajectory against the same selected-sector and U01 sources."""
import argparse
from graphlib import TopologicalSorter
from hashlib import sha256
import importlib.util
from pathlib import Path
import re
import tempfile

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent / "verify.py"
CORE = "5cdcf9725be6304b50324049ef047499648dfe86d429496067a3e34a4af57b8c"
PIN = "a5be76564d7d208788adb009d29442c76077a631"
ADDITIONAL = {
    "GoT.Defs": "gap_of_theory_20261227/GoT/Defs.lean",
    "LatticeGap.Fields": "lattice_gap_statement_20261229/LatticeGap/Fields.lean",
    "LatticeGap.Limit": "lattice_gap_statement_20261229/LatticeGap/Limit.lean",
}
LOCAL = "07338e427f7bbbce6bb922c3f1ff94cbd0445ab5b84478d860c9702ee243bbfa"
ROOTS = ("MatchedRows",)
COUNTS = (21, 91, 157, 993)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def parent():
    require(sha256(PARENT.read_bytes()).hexdigest() == CORE, "changed base verifier")
    spec = importlib.util.spec_from_file_location("selected_sector", PARENT)
    core = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(core)
    return core


def sources(core):
    # First check the entire base roster, including local declaration coverage.
    audit, files, graph, reports, _ = core.sources()
    own = {"SelectedSector." + f.stem: f for f in HERE.glob("*.lean")}
    local = "".join(f"{m}\t{core.digest(own[m].read_bytes())}\n" for m in sorted(own))
    require(core.digest(local.encode()) == LOCAL, "changed local source")
    extra = {}
    for m, path in ADDITIONAL.items():
        rel = "n1/research/" + path
        extra[m] = (rel, core.git("show", PIN + ":" + rel))
    require(not (own.keys() & extra.keys()), "local namespace collision")
    extra.update({m: (str(f.relative_to(core.ROOT)), f.read_bytes()) for m, f in own.items()})
    require(not (extra.keys() & files.keys()), "base namespace collision")
    files.update(extra)
    for m, (_, data) in extra.items():
        code = data.decode()
        plain = re.sub(r"/-.*?-/|--[^\n]*", "", code, flags=re.S)
        require(not core.FORBIDDEN.search(plain), "forbidden declaration or tactic " + m)
        imports = re.findall(r"(?m)^import\s+([\w.]+)", plain)
        graph[m] = [x for x in imports if x.partition(".")[0] not in core.EXTERNAL]
        require(all(x in files for x in graph[m]), "unresolved import " + m)
        printed = audit["printed_names"](m, code, audit["PRINT"].findall(code))
        if m in own:
            declared = {"XuGap.SelectedSector." + x for x in core.DECL.findall(plain)}
            require(printed and printed == declared, f"coverage {m}: {declared ^ printed}")
        reports[m] = printed
    # Replay the exact transitive closure of the additional roots, including
    # their shared base objects. The separate parent replay covers all other roots.
    seen, pending = set(), ["SelectedSector." + m for m in ROOTS]
    while pending:
        m = pending.pop()
        if m in seen:
            continue
        seen.add(m)
        pending.extend(graph[m])
    require(extra.keys() <= seen, "unused additional source")
    require(seen - {x for m in seen for x in graph[m]} == {"SelectedSector." + m for m in ROOTS},
            "unexpected root")
    order = tuple(m for m in TopologicalSorter(graph).static_order() if m in seen)
    names = set().union(*(reports[m] for m in order))
    require(len(names) == sum(len(reports[m]) for m in order), "duplicate reports")
    counts = (len(own), sum(len(reports[m]) for m in own), len(order), len(names))
    require(counts == COUNTS, f"coverage mismatch {counts}")
    print(f"PASS running trajectory {counts[0]} local modules / {counts[1]} reports, "
          f"{counts[2]} reachable modules / {counts[3]} distinct reports.", flush=True)
    return (audit, *({m: table[m] for m in order} for table in (files, graph, reports)), order)


def main():
    core = parent()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument("--project", type=Path, default=core.PROJECT)
    parser.add_argument("--mathlib-build", type=Path)
    parser.add_argument("--stage", type=Path)
    parser.add_argument("--resume", action="store_true", help="reuse only your own interrupted stage")
    args = parser.parse_args()
    if args.resume and not args.stage:
        parser.error("--resume requires --stage")
    inputs = sources(core)
    if args.sources_only:
        return
    deps = core.libraries(args.project.resolve(), args.mathlib_build)
    for lib in deps:
        for prefix in {m.partition(".")[0] for m in ADDITIONAL}:
            require(not (Path(lib) / prefix).exists() and not (Path(lib) / (prefix + ".olean")).exists(),
                    "project object in dependency " + lib)
    core.ROOTS = ROOTS  # All batches must load the same, complete trajectory theory.
    if args.stage:
        stage = args.stage.resolve()
        require(stage != core.ROOT and core.ROOT not in stage.parents, "use private scratch outside repo")
        if args.resume:
            require((stage / "reports").is_dir(), "no reports to resume")
        else:
            stage.mkdir(parents=True)
        core.replay(stage, deps, args.resume, *inputs)
    else:
        with tempfile.TemporaryDirectory(prefix="trajectory-") as tmp:
            core.replay(Path(tmp), deps, False, *inputs)


if __name__ == "__main__":
    main()
