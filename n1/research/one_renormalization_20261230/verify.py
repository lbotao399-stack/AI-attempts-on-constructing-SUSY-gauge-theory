"""Compile OneChoice/Split.lean (Lean 4.19.0, Mathlib only) and check its axioms.

    python3 n1/research/one_renormalization_20261230/verify.py [--lean LEAN] [--library DIR ...]
"""
import argparse, os, re, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
THEOREMS = "exists_projection Steps.glue_mem Steps.glue_full Steps.null_count".split()
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
a.add_argument("--lean", default="lean")
a.add_argument("--library", action="append", type=Path, default=[])
a = a.parse_args()
text = (HERE / "OneChoice/Split.lean").read_text()
if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|set_option)\b", re.sub(r"/-.*?-/|--[^\n]*", " ", text, flags=re.S)):
    sys.exit("forbidden word")
env = dict(os.environ)
if a.library:
    env["LEAN_PATH"] = os.pathsep.join(str(x.resolve()) for x in a.library)
with tempfile.TemporaryDirectory() as tmp:
    f = Path(tmp) / "Split.lean"
    f.write_text(text + "".join(f"\n#print axioms OneChoice.{t}" for t in THEOREMS) + "\n")
    p = subprocess.run([a.lean, "-j1", "--trust=0", str(f)], cwd=tmp, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
lists = re.findall(r"depends on axioms: \[([^\]]*)\]", p.stdout)
used = {x.strip() for y in lists for x in y.split(",")}
if p.returncode or "sorry" in p.stdout or len(lists) != len(THEOREMS) or not used <= AXIOMS:
    sys.exit(p.stdout)
print(f"PASS {len(THEOREMS)} theorems use only {', '.join(sorted(used))}.")
