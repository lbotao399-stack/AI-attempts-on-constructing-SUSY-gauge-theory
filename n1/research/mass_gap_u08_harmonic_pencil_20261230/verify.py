"""Focused trust-zero replay. Run under the pinned XuGap project's lake env."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent / "mass_gap_formal_20261227"
MODULES = ("HarmonicPencil", "Geometry", "Source")
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def replay(root, path, expected):
    """Check both kernel acceptance and the complete printed audit."""
    out = root / path.relative_to(root).with_suffix(".olean")
    cmd = ["lean", "-j1", "--trust=0", "-DwarningAsError=true",
           f"--root={root}", "-o", str(out), str(path)]
    env = dict(os.environ, LEAN_NUM_THREADS="1",
               LEAN_PATH=os.pathsep.join([str(root), os.environ["LEAN_PATH"]]))
    run = subprocess.run(cmd, env=env, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True)
    print(path.name, "exit", run.returncode, flush=True)
    print(run.stdout, end="", flush=True)
    run.check_returncode()
    reports = [f"'{name}' depends on axioms: {AXIOMS}" for name in expected]
    if run.stdout.splitlines() != reports or not out.is_file():
        raise ValueError(f"Unexpected audit or missing object for {path.name}")


def main():
    for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        if Path(name).read_bytes() != (PROJECT / name).read_bytes():
            raise ValueError(f"Different XuGap project input: {name}")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    if not version.startswith("Lean (version 4.19.0,"):
        raise ValueError("Expected Lean 4.19.0")
    with tempfile.TemporaryDirectory(prefix="harmonic-pencil-") as tmp:
        root = Path(tmp).resolve()
        package = root / "NonlinearPencil"
        package.mkdir()
        names = []
        for module in MODULES:
            path = package / (module + ".lean")
            data = (HERE / path.name).read_bytes()
            print(hashlib.sha256(data).hexdigest(), path.name, flush=True)
            path.write_bytes(data)
            source = data.decode()
            declared = ["HarmonicPencil." + n for n in
                        re.findall(r"^theorem (\w+)", source, re.M)]
            printed = re.findall(r"^#print axioms (\S+)$", source, re.M)
            if not declared or printed != declared:
                raise ValueError(f"Incomplete public theorem audit in {path.name}")
            replay(root, path, declared)
            names.extend(declared)
        joint = root / "Joint.lean"
        joint.write_text("".join(f"import NonlinearPencil.{m}\n" for m in MODULES)
                         + "".join(f"#print axioms {n}\n" for n in names),
                         encoding="utf-8")
        replay(root, joint, names)
        print(f"PASS {len(MODULES)} fresh modules, {len(names)} individual and "
              f"{len(names)} joint standard-axiom reports")


if __name__ == "__main__":
    main()
