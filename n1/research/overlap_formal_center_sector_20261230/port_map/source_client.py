"""Apply the local Lean client to the verified port, without persisting donor text."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent

# Each row supplies its original namespace and the context of section variables.
# Reading raw declarations straight from disk makes a line change fatal.
BINDINGS = [
    ("YM", "Space/Index", [18], ""),
    ("YM.Lattice", "Lattice/Site", [17], ""),
    ("YM.CF.Cube", "CF/Cubes/Refine", [14], "open YM.Lattice"),
    ("YM.CF.SU", "CF/Matter/Rep", [27, 29, 31], ""),
    ("YM.CF.SU", "CF/Matter/Mass", [19, 36], ""),
    ("YM.CF.Sods", "CF/Sods/City", [10, 11], ""),
    ("YM.CF.Sods", "CF/Sods/Knot", [9], "open YM.CF.SU"),
    ("YM.CF.BPress.Locale", "CF/BPress/Locale/Atlas", [11, 12, 13, 14], "open YM.Lattice"),
    ("YM.CF.BPress.Locale", "CF/BPress/Locale/Cubus", [9],
     "open YM.Lattice\nvariable {s : Side} (R : Hangar s)"),
    ("YM.CF.BPress.House", "CF/BPress/House/Labels", [13, 14, 17],
     "open YM.Lattice YM.CF.BPress.Locale\nvariable {s : Side} (R : Hangar s)"),
]


def source(root, full, core, delta):
    if full:
        return "import YM.CF.Sods.Knot\nimport YM.CF.BPress.House.Labels"
    pins = json.loads((HERE / "source.json").read_text())["files"]
    out = ["set_option autoImplicit false","noncomputable section"]
    for ns, short, indices, context in BINDINGS:
        if core and short in ("CF/Sods/Knot", "CF/Cubes/Refine"):
            continue
        if core and short == "CF/Matter/Mass":
            indices = [36]
        rel = f"YM/{short}.lean"
        raw = (root / rel).read_bytes()
        if hashlib.sha256(raw).hexdigest() != pins[rel]["delta" if delta else "frozen"]:
            raise ValueError("source does not match pinned file " + rel)
        lines = raw.decode().splitlines()
        out.extend(["namespace " + ns, context, *(lines[i-1] for i in indices), "end " + ns])
    return "\n".join(out)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("assembled", type=Path)
    ap.add_argument("objects", type=Path, help="directory of Lean 4.32 supplier oleans")
    ap.add_argument("--full", action="store_true", help="future check after maintainer repairs imports")
    ap.add_argument("--core",action="store_true",help="only Mathlib.Data.PNat.Notation plus supplier")
    ap.add_argument("--delta",type=Path,help="read later source declarations with same frozen Lake env")
    args = ap.parse_args()
    if args.delta and args.full:
        ap.error("delta is for slice only")
    root = args.assembled.resolve()
    lib = args.objects.resolve()
    env = os.environ.copy()
    env["LEAN_PATH"] = str(lib) + os.pathsep + env.get("LEAN_PATH", "")
    cmd = ["lake", "env", "lean"]
    ver = subprocess.check_output(cmd + ["--version"], cwd=root, env=env, text=True)
    if "4.32.0," not in ver:
        raise RuntimeError("wrong Lean for pinned port")
    print(ver.strip())
    print("mode", "full" if args.full else "declaration slice")
    name = "PinCore.lean.in" if args.core else "PinClient.lean.in"
    ns = "PinnedCore" if args.core else "Pinned"
    print(name, "delta" if args.delta else "frozen")
    text = (HERE / name).read_text().replace("-- INPUTS", source(args.delta.resolve() if args.delta else root, args.full, args.core, bool(args.delta)))
    result = subprocess.run(cmd + ["-DwarningAsError=true", "--stdin"], cwd=root,
                            env=env, input=text, text=True, capture_output=True)
    if result.returncode:
        # Only diagnostics, never save or include the temporary input.
        print(result.stdout, result.stderr, file=sys.stderr)
        raise SystemExit(result.returncode)
    names = re.findall(r"^#print axioms (\w+)", text, re.M)
    if names != re.findall(r"^theorem (\w+)", text, re.M):
        raise RuntimeError("missing axiom directive")
    if any(f"'Port1655.{ns}.{n}'" not in result.stdout for n in names):
        raise RuntimeError("incomplete axiom trace")
    print(result.stdout.strip())
    for group in re.findall(r"depends on axioms: \[([^\]]*)\]", result.stdout):
        if set(group.split(", ")) - {"propext", "Quot.sound", "Classical.choice"}:
            raise RuntimeError("unexpected axiom")
    print("PASS", len(names), "pinned client theorems")


if __name__ == "__main__":
    main()
