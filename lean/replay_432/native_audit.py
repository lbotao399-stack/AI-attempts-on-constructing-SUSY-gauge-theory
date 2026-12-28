"""Split the Lean 4.19 collectAxioms scan across disjoint sets of constants."""

from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def audit(out, modules, co, env, jobs):
    mods = sorted(modules)
    program = (HERE / "Audit419.in").read_text()
    program = program.replace("-- MODULES", ",\n    ".join(map(json.dumps, mods)))
    runner = out / "shards"
    runner.mkdir()
    program = program.replace("1 -- PARTS", str(jobs))
    check("0 -- PART" in program, "shard placeholder")

    def scan(i):
        src = runner / f"Shard{i}.lean"
        src.write_text(program.replace("0 -- PART", str(i)))
        log = src.with_suffix(".log")
        with log.open("xb") as f:
            rc = subprocess.run([co, "--trust=0", "-j1", src.name], cwd=runner, env=env,
                                stdin=subprocess.DEVNULL, stdout=f, stderr=subprocess.STDOUT).returncode
        check(rc == 0, f"native scan failed, see {log}")
        lines = list(map(json.loads, log.read_text().splitlines()))
        check(len(lines) >= 1 and lines[-1][0] == i, (i, "completion marker"))
        print("checked shard", i, "of", jobs, flush=True)
        return lines

    rows, ends, extent = {}, {}, None
    with ThreadPoolExecutor(jobs) as pool:
        for i, result in enumerate(pool.map(scan, range(jobs))):
            _, count = result.pop()
            if extent is None:
                extent = count
            check(count == extent, (i, count))
            for k, pair in result:
                check(k in modules, k)
                if isinstance(pair, int):
                    check(i == 0 and k not in ends, (i, k))
                    ends[k] = pair
                    continue
                pos, (name, (tag, axioms)) = pair
                check(pos % jobs == i and pos not in rows, (pos, i))
                check(tag in {"checked", "theorem", "partial", "unsafe", "unsafe axiom"}, (name, tag))
                check(set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}, name)
                rows[pos] = (k, name, tag, axioms)
    check(list(ends) == mods and rows.keys() == set(range(extent)), "incomplete constant inventory")
    totals, names = {}, {}
    first = 0
    with (out / "audit.jsonl").open("x") as log, (out / "native.jsonl").open("x") as raw:
        for k in mods:
            stop, checked, theorems = ends[k], 0, set()
            check(stop >= first, k)
            for i in range(first, stop):
                mod, name, tag, axioms = rows[i]
                check(mod == k, (i, mod, k))
                print(json.dumps([k, i, name, tag, axioms], ensure_ascii=False), file=raw)
                if tag in {"checked", "theorem"}:
                    checked += 1
                if tag == "theorem":
                    check(name not in theorems, name)
                    theorems.add(name)
                    print(json.dumps([k, [name, axioms]], ensure_ascii=False), file=log)
            totals[k] = checked, len(theorems)
            names[k] = theorems
            print(json.dumps([k, totals[k]]), file=log)
            first = stop
    check(first == extent, "wrong total")
    return totals, names
