#!/usr/bin/env python3
"""Deterministic zero-float compiler and axiom gate for the `lean/` foundation suite.

Compiles every `.lean` module in `lean/` in topological dependency order using the
XuGap project toolchain (`leanprover/lean4:v4.19.0`) with
`--trust=0`, scans code tokens with a lexical state machine for forbidden keywords,
verifies every `#print axioms` output uses only `{propext, Quot.sound, Classical.choice}`,
enforces 100% public-theorem `#print axioms` coverage on new foundation modules,
and writes objects only to a private temporary directory. With --joint, import all
foundation modules and the built XuGap library into one environment.
"""

import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

LEAN_DIR = Path(__file__).resolve().parent
PROJECT = LEAN_DIR.parent / "n1/research/mass_gap_formal_20261227"

MODULES = [
    "WardTruncation.lean",
    "WindingReweighting.lean",
    "WardFirstMoments.lean",
    "ShellTruncation.lean",
    "WardPfaffianContact.lean",
    "PfaffianAlternation.lean",
    "PfaffianBlocking.lean",
    "PfaffianScaling.lean",
    "PfaffianThreshold.lean",
    "ThermalGramCauchy.lean",
    "QuaternionSU2Haar.lean",
    "NovemberAnomalyBridge.lean",
    "CliffordMajoranaGW.lean",
    "NovemberMassShooting.lean",
    "ConnectedWardSchur.lean",
    "MajoranaCoincidentSourceRG.lean",
    "AccretiveSchurStep.lean",
    "MassGapBootstrap.lean",
    "ChiralRootDescent.lean",
    "ChiralMassPolynomial.lean",
    "ShellDescent.lean",
]

STRICT_PUBLIC_COVERAGE_MODULES = {
    "ShellTruncation.lean",
    "ThermalGramCauchy.lean",
    "QuaternionSU2Haar.lean",
    "NovemberAnomalyBridge.lean",
    "CliffordMajoranaGW.lean",
    "NovemberMassShooting.lean",
    "ConnectedWardSchur.lean",
    "MajoranaCoincidentSourceRG.lean",
    "AccretiveSchurStep.lean",
    "MassGapBootstrap.lean",
    "ChiralRootDescent.lean",
    "ChiralMassPolynomial.lean",
    "ShellDescent.lean",
}

ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
FORBIDDEN_TOKENS = re.compile(
    r"\b(?:sorry|admit|axiom|unsafe|partial|implemented_by|extern)\b"
)
PUBLIC_THEOREM_DECL = re.compile(
    r"(?m)^(?:\s*)(?!private\b)(?:@\[[^\]]*\]\s*)*(?:protected\s+|noncomputable\s+)*(?:theorem|lemma)\s+([A-Za-z0-9_']+)\b"
)


def strip_lean_comments_and_strings(text: str) -> str:
    """Single-pass lexical scanner respecting `--` line comments, nested `/- ... -/`
    block comments, and `"..."` string literals so comments/strings cannot mask code."""
    out = []
    n = len(text)
    i = 0
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_string = False
                out.append(" ")
            elif ch == "\n":
                out.append("\n")
            i += 1
            continue

        # Normal code state
        if ch == "-" and nxt == "-":
            in_line_comment = True
            i += 2
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append(" ")
            i += 2
            continue
        if ch == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue

        out.append(ch)
        i += 1

    if block_depth != 0 or in_string:
        raise RuntimeError("Unclosed block comment or string literal in Lean source")
    return "".join(out)


def find_lean_binary() -> str:
    found = shutil.which("lean")
    if found:
        return found
    elan_lean = Path.home() / ".elan" / "bin" / "lean"
    if elan_lean.is_file():
        return str(elan_lean)
    raise RuntimeError("Could not find `lean` binary on PATH or ~/.elan/bin/lean")


def check_joint(lean_bin, out, env):
    """Check import compatibility with the library built by the XuGap project."""
    import runpy

    gate = runpy.run_path(str(PROJECT / "verify.py"))
    _, data = gate["read_inputs"]()
    build = PROJECT / ".lake/build/lib/lean"
    for name, expected in data["modules"].items():
        root = PROJECT if name.startswith("XuGap.") else LEAN_DIR
        rel = Path(*name.split("."))
        gate["blob"](root / rel.with_suffix(".lean"), expected)
        if not (build / rel.with_suffix(".olean")).is_file():
            raise RuntimeError(f"Missing {name}. Run lake build XuGap in {PROJECT}")
    if not (build / "XuGap.olean").is_file():
        raise RuntimeError(f"Run lake build XuGap in {PROJECT}")
    libs = gate["run"]("lake", "env", "printenv", "LEAN_PATH", env=env)
    paths = [Path(p) for p in libs.split(os.pathsep) if p]
    paths = [(PROJECT / p).resolve() for p in paths if (PROJECT / p).resolve() != out]
    if build.resolve() not in paths:
        raise RuntimeError("XuGap project library missing from Lake search path")
    header = "".join(f"import {Path(m).stem}\n" for m in MODULES) + "import XuGap\n"
    names = {"WardTruncation.centered_error_bound", "XuGap.MultipletChart.gap_from_continuum"}
    src = header + "".join(f"#print axioms {name}\n" for name in sorted(names))
    joint = dict(env, LEAN_PATH=os.pathsep.join(map(str, [out, *paths])))
    msg = gate["run"](lean_bin, "-j1", "--trust=0", "--stdin", env=joint, input=src)
    seen = set()
    for line in re.sub(r"\n[ \t]+", " ", msg).splitlines():
        match = gate["AUDIT"].fullmatch(line)
        if not match or match[1] in seen:
            raise RuntimeError(f"Unexpected joint report: {line}")
        if match[2] and not set(match[2].split(", ")) <= ALLOWED_AXIOMS:
            raise RuntimeError(f"Unexpected axiom: {line}")
        seen.add(match[1])
    if seen != names:
        raise RuntimeError(f"Missing joint reports: {names - seen}")
    print(msg)
    print(f"JOINT IMPORT PASSED: {len(MODULES)} foundation modules and XuGap")


def foundation_env(out: Path):
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
    env.update(LEAN_PATH=str(out), LEAN_NUM_THREADS="1")
    return env


def compile_suite(out: Path) -> dict[str, str]:
    """Build into the caller’s empty project output. Return reports for the shared roots."""
    if any(out.iterdir()):
        raise ValueError("expected an empty output directory")
    reports = {}
    lean_bin = find_lean_binary()
    toolchain = (PROJECT / "lean-toolchain").read_text(encoding="utf-8").strip()
    ver = subprocess.check_output([lean_bin, "--version"], cwd=PROJECT, text=True).strip()
    if toolchain != "leanprover/lean4:v4.19.0" or "version 4.19.0," not in ver or "commit 6caaee842e94," not in ver:
        raise RuntimeError(f"Expected pinned toolchain {toolchain} (4.19.0), got: {ver}")

    disk_lean = sorted(p.name for p in LEAN_DIR.glob("*.lean"))
    if sorted(MODULES) != disk_lean:
        raise RuntimeError(
            f"Module list mismatch: MODULES={sorted(MODULES)} vs disk={disk_lean}"
        )

    env = foundation_env(out)
    total_checked_axioms = 0

    for mod in MODULES:
        src_path = LEAN_DIR / mod
        raw = src_path.read_text(encoding="utf-8")
        cleaned = strip_lean_comments_and_strings(raw)
        bad = FORBIDDEN_TOKENS.findall(cleaned)
        if bad:
            raise RuntimeError(f"{mod}: forbidden token(s) in source: {bad}")

        olean = out / (src_path.stem + ".olean")
        res = subprocess.run(
            [lean_bin, "-j1", "--trust=0", "-R", str(LEAN_DIR), "-o", str(olean), str(src_path)],
            cwd=PROJECT,
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
        )
        if res.returncode != 0:
            raise RuntimeError(
                f"{mod}: lean exited with {res.returncode}\n{res.stdout}\n{res.stderr}"
            )
        if res.stderr.strip():
            raise RuntimeError(f"{mod}: unexpected stderr/warnings:\n{res.stderr}")

        audited_short_names = set()
        mod_axioms = 0
        merged_lines = []
        for raw_line in res.stdout.splitlines():
            if not raw_line.strip():
                continue
            if raw_line[0].isspace() and merged_lines:
                merged_lines[-1] = merged_lines[-1] + " " + raw_line.strip()
            else:
                merged_lines.append(raw_line.strip())
        for line in merged_lines:
            m_none = re.match(r"^'([^']+)' does not depend on any axioms$", line)
            if m_none:
                audited_short_names.add(m_none.group(1).split(".")[-1])
                mod_axioms += 1
                continue
            m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line)
            if not m:
                raise RuntimeError(f"{mod}: unexpected compiler output line: {line}")
            decl, ax_str = m.group(1), m.group(2)
            axs = {a.strip() for a in ax_str.split(",") if a.strip()}
            disallowed = axs - ALLOWED_AXIOMS
            if disallowed:
                raise RuntimeError(f"{mod}: {decl} uses disallowed axioms: {disallowed}")
            audited_short_names.add(decl.split(".")[-1])
            mod_axioms += 1

        if mod_axioms == 0:
            raise RuntimeError(f"{mod}: zero `#print axioms` declarations verified")

        if mod in STRICT_PUBLIC_COVERAGE_MODULES:
            public_thms = set(PUBLIC_THEOREM_DECL.findall(cleaned))
            missing = sorted(public_thms - audited_short_names)
            if missing:
                raise RuntimeError(
                    f"{mod}: public theorem(s) missing `#print axioms`: {missing}"
                )

        total_checked_axioms += mod_axioms
        print(f"  [PASS] {mod}: {mod_axioms} audited declarations (0 sorry, 0 custom axioms)")
        reports[src_path.stem] = res.stdout

    print(
        f"LEAN SUITE VERIFIED: {len(MODULES)} modules, "
        f"{total_checked_axioms} kernel-checked declarations under {ver}"
    )
    return reports


def main() -> int:
    if sys.argv[1:] not in ([], ["--joint"]):
        raise SystemExit("usage: python3 -I lean/verify_lean_suite.py [--joint]")
    with tempfile.TemporaryDirectory(prefix="xu-foundations-") as scratch:
        out = Path(scratch).resolve()
        compile_suite(out)
        if sys.argv[1:] == ["--joint"]:
            check_joint(find_lean_binary(), out, foundation_env(out))
    return 0


if __name__ == "__main__":
    sys.exit(main())
