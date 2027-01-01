"""Cold packet compilation in a second directory, using only the locked external modules."""

from hashlib import sha256
import json
from pathlib import Path
import os
import re
import subprocess
import sys

packet = Path(__file__).resolve().parent
project = packet.parent / "mass_gap_formal_20261227"
first, stage, lean = map(lambda p: Path(p).resolve(), sys.argv[1:])
stage.mkdir(parents=True, exist_ok=False)
manifest = json.loads((project / "lake-manifest.json").read_text())
libs = [p.resolve() for t in manifest["packages"]
        if (p := project / ".lake/packages" / t["name"] / ".lake/build/lib/lean").is_dir()]
env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
env.update(LEAN_PATH=os.pathsep.join(map(str, [stage, *libs])), LEAN_NUM_THREADS="1")
external = 0
for key in first.rglob("*.olean"):
    if key.is_symlink():
        t = stage / key.relative_to(first)
        t.parent.mkdir(parents=True, exist_ok=True)
        t.symlink_to(key.resolve(strict=True))
        external += 1
if external != 3815:
    raise ValueError(f"input count {external}")

done = set()
def compile_file(m):
    if m in done:
        return
    path = Path(m.replace(".", "/")).with_suffix(".lean")
    text = (packet / path).read_text()
    for dep in sorted(re.findall(r"^import (LatticeCharacter\.\S+)", text, re.M), reverse=True):
        compile_file(dep)
    target = stage / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text)
    out = path.with_suffix(".olean")
    command = [lean, "--trust=0", "-j1", "-DwarningAsError=true", "-o", out, path]
    result = subprocess.run(command, cwd=stage, env=env, text=True, capture_output=True)
    if result.returncode or result.stderr:
        raise ValueError(result.stdout + result.stderr)
    (stage / (m + ".log")).write_text(result.stdout)
    done.add(m)
    print(m, sha256((stage / out).read_bytes()).hexdigest(), flush=True)


for file in sorted((packet / "LatticeCharacter").glob("*.lean"), reverse=True):
    compile_file("LatticeCharacter." + file.stem)
for m in done:
    for key in [m.replace(".", "/") + s for s in (".lean", ".olean")] + [m + ".log"]:
        if (stage / key).read_bytes() != (first / key).read_bytes():
            raise ValueError(f"changed {key}")
if len(done) != 55:
    raise ValueError("missing modules")
print("PASS 55 modules with identical sources, objects and reports")
