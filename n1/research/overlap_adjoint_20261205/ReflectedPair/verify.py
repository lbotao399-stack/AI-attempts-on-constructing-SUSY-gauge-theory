"""Check the signed table reduction against a completed PhysicalSelection build."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PIN = "d166fd5f374cb55a3659b9b37fc45402be808fea"
PLAN = "1a3d8dbf126fda5146d72f41f07ac4df882d763390c3f106e63cdcde02f74567"
FINITE = "fd95883be7f07b48d88fa9f0a011a462d1392146731298f102cc4e1fbe8f6456"
LOCAL = "GramLimit SignedPrice HeatOrder FiniteWords PhysicalRows Measured".split()
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def audit(output, names):
    lines = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", output, re.M)
    check(len(lines) == len(names) and {n for n, _ in lines} == names, output)
    for name, used in lines:
        check(set(map(str.strip, used.split(","))) <= AXIOMS, name + ": " + used)


def replay(stage, parent, deps):
    # Parent objects are trusted. Check the source plan and the completion receipts.
    cache = parent / "lib"
    rec = json.loads((parent / "single.json").read_bytes())
    check(rec["inputs"] == PLAN == digest((parent / "inputs.json").read_bytes()), "parent sources")
    check(rec["audit"] == digest((parent / "audit.json").read_bytes()), "parent audit")
    check((rec["modules"], rec["reports"], rec["new_reports"]) == (2926, 10140, 103),
          "incomplete parent replay")
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
    env.update(LEAN_PATH=os.pathsep.join([str(stage), str(cache), deps]), LEAN_NUM_THREADS="1")
    version = subprocess.check_output(["lean", "--version"], text=True, env=env)
    check("version 4.19.0," in version and "6caaee842e94" in version, version)
    print(version.strip(), flush=True)
    lean = ["lean", "-j1", "--trust=0", "-DwarningAsError=true", "-s65536", "-DElab.async=false"]

    def compile_one(module, data):
        rel = Path(*module.split(".")).with_suffix(".lean")
        (stage / rel).parent.mkdir(parents=True, exist_ok=True)
        (stage / rel).write_bytes(data)
        run = subprocess.run([*lean, "-o", rel.with_suffix(".olean"), rel], cwd=stage, env=env,
                             text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        check(run.returncode == 0, module + "\n" + run.stdout)
        check("sorryAx" not in run.stdout, module)
        print("checked", module, flush=True)
        return run.stdout

    raw = (HERE / "finite.json").read_bytes()
    check(digest(raw) == FINITE, "finite manifest")
    records = json.loads(raw)
    (stage / "XuGap").mkdir()
    for p in (cache / "XuGap").glob("*.olean"):
        check("XuGap." + p.stem not in records, "module collision " + p.name)
        (stage / "XuGap" / p.name).symlink_to(p)
    for name, item in records.items():
        data = subprocess.check_output(["git", "show", PIN + ":" + item["path"]], cwd=ROOT)
        check(digest(data) == item["sha256"], name)
        compile_one(name, data)
    names = set()
    for file in LOCAL:
        data = (HERE / (file + ".lean")).read_bytes()
        printed = re.findall(r"^#print axioms (\S+)$", data.decode(), re.M)
        check(printed and not names.intersection(printed), file)
        names.update(printed)
        audit(compile_one("ReflectedPair." + file, data), set(printed))
    check(len(names) == 27, "unexpected local report count")
    single = "import ReflectedPair.Measured\n" + "".join(f"#print axioms {n}\n" for n in sorted(names))
    audit(compile_one("SignedAudit", single.encode()), names)
    print(f"PASS {len(records)} finite modules, {len(LOCAL)} local modules, {len(names)} local "
          "reports repeated through one import. PhysicalSelection objects reused.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--physical", type=Path, required=True)
    parser.add_argument("--dependencies", required=True, help="absolute Mathlib library search path")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        replay(Path(tmp), args.physical.resolve(), args.dependencies)
