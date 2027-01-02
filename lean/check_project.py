"""Check the foundation and XuGap modules in one clean Lean 4.19 build.

Use the existing Lake workspace, its exact manifest and XuGap's proof inventory.
No score or receipt is written. The external November port has its own upstream
compiler requirements and remains outside this in-tree proof graph.
"""
import os
from pathlib import Path
import re
import runpy
import tempfile

ROOT = Path(__file__).resolve().parent.parent
PROJECT = ROOT / "n1/research/mass_gap_formal_20261227"


def check(out: Path):
    xu = runpy.run_path(str(PROJECT / "verify.py"))
    require, run, core = xu["require"], xu["run"], xu["CORE"]
    require(core["PROJECT"] == PROJECT, "different project roots")
    rows, data = xu["read_inputs"]()
    reports = core["compile_suite"](out)
    expected = {"XuGap." + p.stem for p in (PROJECT / "XuGap").glob("*.lean")}
    require({tag for tag in data["modules"] if tag.startswith("XuGap.")} == expected,
            "XuGap inventory mismatch")
    shared = set(data["modules"]) - expected
    require(shared == {"MassGapBootstrap", "ChiralRootDescent"}, "unexpected shared roots")

    # Keep imported library objects, excluding the workspace build and ambient LEAN_PATH.
    raw = run("lake", "env", "printenv", "LEAN_PATH",
              env={k: v for k, v in os.environ.items() if k != "LEAN_PATH"})
    packages = (PROJECT / ".lake/packages").resolve()
    libs = [(PROJECT / p).resolve() for p in raw.split(os.pathsep) if p]
    paths = [str(p) for p in libs if p.is_relative_to(packages)]
    require(paths and not any((Path(p) / "XuGap").exists() for p in paths),
            "expected only pinned libraries")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *paths]), LEAN_NUM_THREADS="1")
    owners = {}
    for i, (tag, pin) in enumerate(data["modules"].items(), 1):
        rel = Path(*tag.split(".")).with_suffix(".lean")
        src = (PROJECT if tag in expected else core["LEAN_DIR"]) / rel
        xu["blob"](src, pin)
        code = xu["CLEAN"](src.read_text(encoding="utf-8"))
        require(not core["FORBIDDEN_TOKENS"].search(code), f"forbidden code {tag}")
        require(not xu["EXTRA"].search(re.sub(r"#print\s+axioms", "", code)), f"extra trust {tag}")
        obj = out / rel.with_suffix(".olean")
        if tag in shared:
            require(obj.is_file(), f"missing shared object {tag}")
            log = reports[tag]
        else:
            obj.parent.mkdir(exist_ok=True, parents=True)
            log = run("lean", "-j1", "--trust=0", "-R", str(PROJECT), "-o", str(obj),
                      str(src), env=env)
        names = xu["audit"](log, code, tag)
        if tag == xu["U1_TARGET_MODULE"]:
            names.remove(xu["U1_TARGET"])
        require(not names.intersection(owners), f"duplicate {tag}")
        owners.update({name: tag for name in names})
        print(f"{i}/{len(data['modules'])}  {tag}  {len(names)} checked", flush=True)

    umbrella = (PROJECT / "XuGap.lean").read_text().splitlines()
    require(umbrella and all(line.startswith("import ") and line[7:] in expected for line in umbrella),
            "unexpected umbrella content")
    require(not run("lean", "-j1", "--trust=0", "-o", str(out / "XuGap.olean"),
                    "XuGap.lean", env=env), "umbrella diagnostics")
    roots = sorted(expected | set(reports) | {"XuGap"})
    joint = "".join(f"import {name}\n" for name in roots)
    require(not run("lean", "-j1", "--trust=0", "--stdin", env=env, input=joint),
            "joint import diagnostics")
    typed = xu["check_unconditional_type"](data, owners, env)
    total = xu["score"](rows, data, set(owners), typed)
    require((PROJECT / "SCORE.md").read_text() == xu["report"](rows, data, total),
            "stale Xu scorecard")
    print(f"Joint import passed for {len(roots)} modules. "
          f"{len(owners)} Xu declarations checked. Typed unconditional theorem: {typed}.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="lean-joint-") as tmp:
        check(Path(tmp))
