"""Check whether a port uses the same elaborated terms as the original SU(5) proof.

Called from check_chiral_source.py after the original and ported builds.
This is a syntactic comparison, not an inference of physical equivalence.
"""
from collections import Counter, defaultdict, deque
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_closure import roots
from check_november import prepare, require
from receipt import sources


def changes(dependencies, direct):
    """Shortest paths from matching declarations to a change or the edge of the sample."""
    backwards = defaultdict(set)
    for name, deps in dependencies.items():
        for d in deps:
            require(d in dependencies, f"missing reference {d}")
            backwards[d].add(name)
    paths = {n: (n,) for n in sorted(direct)}
    todo = deque(paths)
    while todo:
        n = todo.popleft()
        for p in sorted(backwards[n]):
            if p not in paths:
                paths[p] = (p,) + paths[n]
                todo.append(p)
    return paths


def report(output, goals, original, project):
    records = {}
    parts = {}
    types = {}
    modules = {}
    lines = output.strip().splitlines()
    for line in lines[:-1]:
        n, m, kind, status, nt, *deps = line.split("\t")
        require(n not in records and m in project, f"unexpected declaration {m}.{n}")
        require(kind in ("theorem", "other") and
                status in ("outside", "absent", "type", "body", "shape", "same"), "unknown kind")
        require((m not in original) == (status == "outside"), f"wrong sample for {m}")
        require(0 <= int(nt) <= len(deps), f"wrong type edge count for {n}")
        records[n] = (kind, status)
        parts[n], types[n], modules[n] = deps, deps[:int(nt)], m
    require(lines[-1] == f"DONE\t{len(goals)}\t{len(records)}\t{len(original)}", "incomplete trace")
    require(all(modules.get(n) == m for m, n in goals), "wrong root")
    shared = {n for n, (_, status) in records.items() if status != "outside"}
    directly = {n for n, (_, status) in records.items() if status != "same"}
    paths = changes(parts, directly)

    def category(n):
        status = records[n][1]
        if status != "same":
            return status
        if n not in paths:
            return "same throughout"
        return "imported change" if records[paths[n][-1]][1] != "outside" else "outside sample"

    def describe(title, names):
        print(title, len(names), "in", len({modules[n] for n in names}), "modules")
        print(" ", dict(sorted(Counter(category(n) for n in names).items())))

    print("Selected port declarations", len(records), "in", len(set(modules.values())), "modules")
    describe("Declarations in shared modules", shared)
    describe("Theorems in shared modules", {n for n in shared if records[n][0] == "theorem"})
    for _, n in goals:
        if not n.startswith("Paper.step"):
            continue
        todo, seen = [n], set()
        while todo:
            t = todo.pop()
            if t not in seen:
                seen.add(t)
                todo.extend(parts[t])
        describe(n, seen & shared)
        if n == "Paper.step02":
            ym = {d for d in seen if modules[d].startswith("YM.")}
            require(ym and ym <= shared and not ym & paths.keys(), "the Step 2 inputs changed")
    for n in ("YM.CF.Lat.turnX", "YM.CF.Lat.turn", "YM.CF.Lat.Vect",
              "YM.CF.SU.Pair.pairM", "YM.CF.SU.Sheet", "YM.CF.WilsonFrame.gap"):
        require(n in shared, f"missing example {n}")
        print(n, category(n))
        for d in parts[n]:
            if d in paths:
                print(" ", "type" if d in types[n] else "body", "->", " -> ".join(paths[d]),
                      records[paths[d][-1]][1])
    require(records["YM.CF.Lat.Vect"][1] == "body" and records["YM.CF.Lat.turn"][1] == "type",
            "the source comparison has changed")
    require(records["YM.CF.Lat.turnX"][1] == "same" and "YM.CF.Lat.turnX" in paths,
            "the action example changed")
    require("YM.CF.WilsonFrame.gap" not in paths, "the original overlap gap changed")
    print("PASS compared expressions only. Kernel correctness and physical transfer are separate.")


def compare(root, base, files):
    _, command = prepare(root)
    goals = roots()
    objects = {path[:-5].replace("/", "."): (base / path).with_suffix(".olean") for path in files}
    project = {p[:-5].replace("/", ".") for p in sources(root / "project") if p.endswith(".lean")}
    top = sorted({m.split(".")[0] for m in project})
    command("lake", "build", *sorted({m for m, _ in goals}))
    data = "".join(m+"\n" for m in top) + "".join(f"{m}\t{path}\n" for m, path in objects.items())
    out = command("lake", "env", "lean", "--run", str(HERE / "Compare.lean"),
                  *(f"{m}:{n}" for m, n in goals), capture=True, data=data)
    report(out, goals, set(objects), project)
