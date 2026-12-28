"""Exact source closure and fresh trust-zero replay for the actual original exterior Berezin and all-rank auxiliary support packet."""
import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AUDIT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
TIMEOUT = int(os.environ.get("LEAN_REPLAY_TIMEOUT", "1800"))
MATHLIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"


def run(cwd, *args, env=None):
    p = subprocess.run(args, cwd=cwd, capture_output=True, text=True, env=env, timeout=TIMEOUT)
    if p.returncode or p.stderr.strip():
        raise RuntimeError(f"{args} exit {p.returncode}\n{p.stdout}\n{p.stderr}")
    return p.stdout.strip()


def load(root):
    records = json.loads((HERE / "PINNED_AUDIT.json").read_text())
    order = {}
    counts = {"base": [0, 0], "prior": [0, 0], "new": [0, 0]}
    for r in records:
        mod = r["module"]
        if mod in order:
            raise ValueError(f"duplicate module {mod}")
        path = (HERE if r["kind"] == "new" else root) / r["path"]
        data = path.read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        if blob != r["blob"] or hashlib.sha256(data).hexdigest() != r["sha256"]:
            raise ValueError(f"source mismatch {path}")
        code = data.decode()
        for line in code.splitlines():
            if line.startswith("import "):
                for dep in line.split()[1:]:
                    if dep.startswith(("Mathlib", "Batteries.", "Lean.", "Std.")) or dep in {"Aesop", "Batteries", "Qq", "Lean", "Std"}:
                        continue
                    if dep not in order:
                        raise ValueError(f"missing or late import {mod}: {dep}")
        names = re.findall(r"(?m)^#print axioms\s+([\w.']+)\s*$", code)
        if len(names) != r["prints"] or len(names) != len(set(names)):
            raise ValueError(f"audit roster {mod}")
        if r["kind"] == "new":
            stripped = re.sub(r"/-.*?-/|--[^\n]*", "", code, flags=re.S)
            if re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|opaque)\b", stripped):
                raise ValueError(f"forbidden trust construct {mod}")
        order[mod] = (data, names)
        counts[r["kind"]][0] += 1
        counts[r["kind"]][1] += len(names)
    if counts != {"base": [0, 0], "prior": [60, 460], "new": [28, 134]}:
        raise ValueError(f"unexpected source roster {counts}")
    print(f"PASS exact source closure and audit roster {counts}")
    return order


def audit_lines(mod, data, out):
    # The reviewed Lean 4.19 output in the original
    # denominator packet ROOT_AUDIT.txt:2 contains this
    # one tactic suggestion. Keep every other diagnostic fatal, including
    # a repeated suggestion or one in any different source.
    if (mod == "XuGap.ActualU2GWAlgebra" and hashlib.sha256(data).hexdigest() ==
            "db84a54fa091c2948afcea208cfe7a1b013248fe562990d45c104b46a7dfb2f4"):
        out = out.removeprefix("Try this: abel_nf\n")
    return re.sub(r"\n[ \t]+", " ", out).splitlines()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo-root", type=Path, default=HERE.parents[2])
    ap.add_argument("--sources-only", action="store_true")
    a = ap.parse_args()
    root = a.repo_root.resolve()
    order = load(root)
    if a.sources_only:
        return
    project = root / "n1/research/mass_gap_formal_20261227"
    if "version 4.19.0," not in run(project, "lean", "--version"):
        raise ValueError("Lean version")
    pkgs = json.loads((project / "lake-manifest.json").read_text())["packages"]
    if [p["rev"] for p in pkgs if p["name"] == "mathlib"] != [MATHLIB]:
        raise ValueError("Mathlib revision")
    for p in pkgs:
        if run(project, "git", "-C", str(project / ".lake/packages" / p["name"]), "rev-parse", "HEAD") != p["rev"]:
            raise ValueError(f"package pin {p['name']}")
    # Lake emits project-relative entries. Rebuild only against the pinned
    # package objects, without any already built XuGap modules.
    external = [str(project / ".lake/packages" / p["name"] / ".lake/build/lib/lean")
                for p in pkgs]
    with tempfile.TemporaryDirectory(prefix="actual-u02-exterior-") as t:
        overlay = Path(t)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(overlay), *external]))
        seen = set()
        for mod,(data,names) in order.items():
            src = (overlay / Path(*mod.split("."))).with_suffix(".lean")
            src.parent.mkdir(parents=True, exist_ok=True)
            src.write_bytes(data)
            # Resolve lean-toolchain from the pinned project, even when
            # elan has no global default. -R keeps sources in the overlay.
            out = run(project, "lean", "-j1", "--trust=0", "-R", str(overlay),
                      "-o", str(src.with_suffix(".olean")), str(src), env=env)
            actual = set()
            for line in audit_lines(mod, data, out):
                m = AUDIT.fullmatch(line)
                if not m:
                    raise ValueError(f"unexpected compiler output {mod}: {line}")
                name, axioms = m.groups()
                if set(axioms.split(", ") if axioms else []) - ALLOWED or name in actual:
                    raise ValueError(f"invalid axiom report {line}")
                actual.add(name)
            if len(actual) != len(names) or any(n not in actual and not any(a.endswith("." + n) for a in actual) for n in names) or seen & actual:
                raise ValueError(f"kernel audit roster differs {mod}")
            seen |= actual
            print(f"{mod}: {len(actual)}",flush=True)
    print("PASS fresh closure replay, standard axioms only")


if __name__ == "__main__":
    main()
