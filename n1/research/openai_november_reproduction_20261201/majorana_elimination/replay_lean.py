"""Rebuild the pinned November source slices and the physical restriction theorem."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

PACKET = Path(__file__).resolve().parent
RECEIPT = json.loads((PACKET / "lean_receipt.json").read_text())


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def capture(command, directory, env=None):
    return subprocess.check_output(command, cwd=directory, env=env, text=True).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("qcd", type=Path, help="OpenAI-QCD-20261104 source directory")
    parser.add_argument("chiral", type=Path, help="OpenAI-chiral-20261115 source directory")
    parser.add_argument("project", type=Path, help="Lake project with the pinned Mathlib already built")
    parser.add_argument("--bin", type=Path, required=True, help="Lean 4.32 bin directory")
    args = parser.parse_args()
    binaries = args.bin.resolve()
    project = args.project.resolve()
    packages = (project / ".lake/packages").resolve()
    mathlib = packages / "mathlib"
    lean = binaries / "lean"
    env = dict(os.environ, PATH=str(binaries) + os.pathsep + os.environ["PATH"], LEAN_NUM_THREADS="1")
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    if capture(["git", "rev-parse", "HEAD"], mathlib) != RECEIPT["mathlib"]:
        raise ValueError("Mathlib revision mismatch")
    if "version 4.32.0," not in capture([lean, "--version"], project).lower():
        raise ValueError("Lean version mismatch")
    search = capture([binaries / "lake", "env", "printenv", "LEAN_PATH"], project, env)
    deps = [str(p) for entry in search.split(os.pathsep)
            if (p := (project / entry).resolve()).is_relative_to(packages)]
    if str(mathlib / ".lake/build/lib/lean") not in deps:
        raise ValueError("Mathlib objects missing")
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        for key, source in (("qcd", args.qcd.resolve() / "proof"), ("chiral", args.chiral.resolve())):
            objects = root / key
            objects.mkdir()
            env["LEAN_PATH"] = os.pathsep.join([str(objects), *deps])
            for row in RECEIPT[key]["modules"]:
                path = Path(*row["module"].split(".")).with_suffix(".lean")
                if sha(source / path) != row["source_sha256"]:
                    raise ValueError(f"Source mismatch at {path}")
                obj = (objects / path).with_suffix(".olean")
                obj.parent.mkdir(exist_ok=True, parents=True)
                subprocess.run([lean, "-j1", "-DautoImplicit=false", "--root=" + str(source),
                                "-o", obj, source / path], env=env, cwd=source, check=True)
            if key == "qcd":
                for module, digest in RECEIPT["extensions"].items():
                    extension = PACKET / (module + ".lean")
                    if sha(extension) != digest:
                        raise ValueError(f"Extension source mismatch at {extension}")
                    subprocess.run([lean, "-j1", "--root=" + str(PACKET), "-o",
                                    objects / (module + ".olean"), extension],
                                   env=env, cwd=PACKET, check=True)
            check = root / "Check.lean"
            checks = RECEIPT[key]["checks"]
            imports = ["import " + name for name in RECEIPT[key]["audit_imports"]]
            check.write_text("\n".join([*imports, *("#print axioms " + name for name in checks)]) + "\n")
            result = capture([lean, "-j1", check], source, env)
            lines = result.splitlines()
            approved = {"[propext]", "[propext, Classical.choice, Quot.sound]"}
            if lines != RECEIPT[key]["axiom_output"] or len(lines) != len(checks):
                raise ValueError(result)
            for declaration, line in zip(checks, lines):
                prefix = f"'{declaration}' depends on axioms: "
                if not line.startswith(prefix) or line[len(prefix):] not in approved:
                    raise ValueError(line)
            print(f"{key}: {len(RECEIPT[key]['modules'])} source modules and {len(checks)} axiom audits passed")


if __name__ == "__main__":
    main()
