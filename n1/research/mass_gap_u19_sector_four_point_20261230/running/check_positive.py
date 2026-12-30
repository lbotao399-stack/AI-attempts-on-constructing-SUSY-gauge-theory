"""Optional integration test of the fenced Lean proof in positive.md with #2045."""
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
EXPECTED = "ef372acc1712d975b2810b774fb4b6a719d881afef546e1c12250b814157d0e9"
NAMES = ["SectorTransfer." + n for n in ("strict_nonfree", "common_nonfree", "sector_equivalence")]


def main(source):
    v = runpy.run_path(str(HERE.parent / "verify.py"))
    pin = v["CAT"]["pinned"]
    manifest = pin((source / "manifest.json").read_bytes(), EXPECTED, "mass transfer manifest")
    names = json.loads(manifest)["sources"]
    for name, entry in names.items():
        stem = source.joinpath(*name.split("."))
        pin(stem.with_suffix(".lean").read_bytes(), entry[-1], name)
        v["check"](stem.with_suffix(".olean").is_file(), "missing compiled " + name)
    inputs = v["CAT"]["inputs"]()[0]
    lean, libs = v["compiler"]()
    fence = chr(96) * 3
    _, code = (HERE / "positive.md").read_text().split(fence + "lean\n")
    code, _ = code.split("\n" + fence)
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        namespace = root / "LatticeGap"
        namespace.mkdir()
        # Lean chooses a single root per namespace. Expose the existing
        # siblings read-only by convention and write only new files here.
        for f in (source / "LatticeGap").iterdir():
            if f.is_dir() or f.suffix == ".olean":
                (namespace / f.name).symlink_to(f)
        for module in ["LatticeGap.Wedge", "LatticeGap.Nonfree", "Check"]:
            stem = Path(*module.split("."))
            target = stem.with_suffix(".olean")
            v["check"](not (root / target).is_symlink(), "overlap with input " + module)
            file = stem.with_suffix(".lean")
            block = (code + "\n").encode() if module == "Check" else inputs[module]
            (root / file).write_bytes(block)
            command = [lean, "-j1", "--trust=0"]
            if module == "Check":
                command.append("-DwarningAsError=true")
            p = subprocess.run(command + ["-o", target, file], cwd=root, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               env=v["environment"]([root, source, *libs]))
            if p.returncode:
                raise SystemExit(module + "\n" + p.stdout)
            if module == "Check":
                v["reports"](module, p.stdout, NAMES)
                print(p.stdout.strip())
                print("PASS sector transfer", hashlib.sha256(block).hexdigest())


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Pass the verified positive mass build directory.")
    main(Path(sys.argv[1]).resolve(strict=True))
