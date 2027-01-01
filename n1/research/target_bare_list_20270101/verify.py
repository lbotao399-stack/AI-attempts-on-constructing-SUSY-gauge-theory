"""Compile this package against compiled imports and check the types and axioms of its five theorems."""

import argparse
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
FILES = ["TargetBareList/Statements", "TargetBareList/Gap", "TargetBareList/Proof", "TargetBareList/GapProof", "Check"]
THEOREMS = ["asksNoMore", "asksNoLess", "root", "gapAsksNoMore", "gapRoot"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--lean", required=True)
p.add_argument("--path", required=True, help="directories with the compiled imports, separated by colons")
p.add_argument("--out", required=True, type=Path, help="a directory that does not exist yet")
a = p.parse_args()

found = {str(f.relative_to(HERE))[:-5] for f in HERE.rglob("*.lean")}
if found != set(FILES):
    raise SystemExit(f"unexpected list of Lean files: {sorted(found ^ set(FILES))}")
out = a.out.resolve()
(out / "TargetBareList").mkdir(parents=True, exist_ok=False)
env = dict(os.environ, LEAN_PATH=f"{out}:{a.path}")
for f in FILES:
    if re.search(r"\b(sorry|axiom|native_decide)\b", (HERE / f"{f}.lean").read_text().replace("#print axioms", "")):
        raise SystemExit(f"forbidden word in {f}")
    r = subprocess.run([a.lean, "-DwarningAsError=true", "-R", str(HERE), "-o", str(out / f"{f}.olean"), str(HERE / f"{f}.lean")],
                       env=env, capture_output=True, text=True)
    if r.returncode:
        raise SystemExit(f"{f} does not compile\n{r.stdout[:3000]}{r.stderr[:1000]}")
    print("compiled", f, flush=True)
seen = {n: set(x.split(", ")) for n, x in re.findall(r"'TargetBareList\.(\w+)' depends on axioms: \[([^\]]*)\]", r.stdout)}
if list(seen) != THEOREMS or any(not x <= AXIOMS for x in seen.values()):
    raise SystemExit(f"axioms: {r.stdout}")
for n, x in seen.items():
    print(n, sorted(x))
print("PASS")
