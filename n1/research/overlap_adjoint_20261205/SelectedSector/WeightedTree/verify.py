#!/usr/bin/env python3
"""Audit the WeightedTree closure, compile exact sources and replay the project kernel."""
from argparse import ArgumentParser
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
INPUT = "d39e8e845dfb782c678f3b26582f2f0e3f32d97e"
LEAN = "8c9756b28d64dab099da31a4c09229a9e6a2ef35"
MATHLIB = "81a5d257c8e410db227a6665ed08f64fea08e997"
BUILT = "2f48fc7a283f3cd97ede25e259181a0b0f7dd4a7d768e371f6819a4d89573ff3"
MANIFEST = "5b826260f6ff0ce8ce8c026c50af90616ed54e11ebee8dd85ff50d888a580c3b"
LOCAL = "e339992b08f313cf6eb8764361c074f84a0ecce9df9c969c4633889f8c26752c"
KERNEL = "bb764c28914758dbf862f28b197682e3a2906b3fe45d915a4ac9c99d9da36643"
ROOTS = (
    "WeightedTree.Actual",
)
REPORT = re.compile(
    r"'([^'\s]+(?:'[^\s']*)*)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(ok, label):
    if not ok:
        raise ValueError(label)


def digest(data):
    return sha256(data).hexdigest()


def fingerprint(data):
    return digest(json.dumps(data, sort_keys=True, separators=(",", ":")).encode())


def module_path(module):
    return Path(module.replace(".", "/") + ".lean")


def port(m, raw):
    edits = {
        'B7ActualOldOrderedWordGaugeSelectedColumns432': [
            ('not_forall,Classical.not_imp', 'not_forall'),
        ],
        'B7ActualOldOriginalPolarityGaugeConjugation432': [
            ("map_smul' c A:=by simp [mul_smul_comm,smul_mul_assoc]", "map_smul' c A:=by simp"),
        ],
        'B7ActualOldPhysicalColorGaugeDet432': [
            ('simp [adMatrix,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]', 'simp [adMatrix]'),
        ],
        'XuGap.ActualU1GaugeContinuityU01': [
            ('import Mathlib.Analysis.Complex.Basic', 'import Mathlib.Analysis.Complex.Basic\nimport Mathlib.Analysis.Normed.Module.FiniteDimension'),
            ('simpa [collar] using continuous_parametric_integral_of_continuous', 'unfold collar\n  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous'),
            ('  apply continuous_finset_prod\n  intro x _\n  apply continuous_finset_prod\n  intro μ _\n  apply continuous_finset_prod', '  apply continuous_finsetProd\n  intro x _\n  apply continuous_finsetProd\n  intro μ _\n  apply continuous_finsetProd'),
            ('by unfold Mat2 Matrix; infer_instance', 'inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))'),
        ],
        'B7ActualOldPhysicalColorGaugeOrthogonal432': [
            ('if_pos hh,if_pos hj,Matrix.star_apply', 'if_pos hh,if_pos hj'),
        ],
        'B7ActualOldPhysicalShiftFullGauge432': [
            ('adjoint_mul,mul_smul_comm,smul_mul_assoc,mul_assoc', 'adjoint_mul,mul_assoc'),
        ],
        'B7ActualOldPhysicalGaugeSpinCommute432': [
            ('groupMatrix_apply,Matrix.reindex_apply,Matrix.blockDiagonal_apply,siteSlotReindex,\n    Matrix.kronecker,Matrix.kroneckerMap,Matrix.one_apply] <;> split_ifs', 'groupMatrix_apply,Matrix.reindex_apply,Matrix.blockDiagonal_apply,siteSlotReindex,\n    Matrix.kroneckerMap,Matrix.one_apply]\n  split_ifs'),
            ('liftSpin,Matrix.reindex_apply,Matrix.blockDiagonal_apply,siteSlotReindex,\n    Matrix.kronecker,Matrix.kroneckerMap,Matrix.one_apply] <;> split_ifs', 'liftSpin,Matrix.reindex_apply,Matrix.blockDiagonal_apply,siteSlotReindex,\n    Matrix.kroneckerMap,Matrix.one_apply]\n  split_ifs'),
        ],
        "ActualSelectedRatioOccurrence432": [
            ('variable {G I : Type*}', 'variable {G I : Type}'),
            ('variable {G I Γ : Type*}', 'variable {G I Γ : Type}'),
            ('cases q <;> decide', 'cases q <;> simp [ratioEndpoints]'),
            ('  have hs:=Real.sq_sqrt (norm_nonneg (ratioCoefficient A O source β g loc q))\n', ''),
            ('    rw [mul_assoc]\n', ''),
            ('simp [Matrix.add_mul,Matrix.one_mul]', 'simp [Matrix.add_mul]'),
            ("rw [pow_succ',Matrix.neg_mul,neg_neg]", "rw [pow_succ' (-E) (k+1),Matrix.neg_mul,neg_neg]"),
            ('theorem actualRatioEndpointCount', 'omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] in\ntheorem actualRatioEndpointCount'),
            ('theorem actualRatioExponent_bound', 'omit [Fintype I] [DecidableEq I] in\ntheorem actualRatioExponent_bound'),
            ('theorem selectedRatioF0_bound', 'omit [Fintype Γ] in\ntheorem selectedRatioF0_bound'),
            ('theorem selectedRatioRho_bound', 'omit [Fintype I] in\ntheorem selectedRatioRho_bound'),
            ('theorem selectedRatioCoordinateSmall', 'omit [Fintype I] in\ntheorem selectedRatioCoordinateSmall'),
            ('theorem selectedRatioEndpointMass', 'omit [Fintype G] [DecidableEq G] in\ntheorem selectedRatioEndpointMass'),
            ('simpa [selectedRatioRho]', 'simpa [selectedRatioRho, show (16:ℝ)*2=32 by norm_num]'),
        ],
        "OriginalActualNativeFlatPatchGap851": [
            ("  change |a e|≤|Q|+C*Real.sqrt (curlEnergy a P)\n", ""),
            ("add_le_add_right (abs_add_le _ _) _", "add_le_add (abs_add_le _ _) le_rfl"),
            ("add_le_add_left ht _", "add_le_add le_rfl ht"),
        ],
        "OriginalActualNativeAxialWitnessGenerator851": [
            ("open scoped BigOperators", "open scoped BigOperators Fin.CommRing"),
            ("simp [advance,add_assoc,add_comm,add_left_comm]", "simp [advance,add_comm,add_left_comm]"),
            ("simp [add_comm]", "simp"),
        ]
    }
    for before, after in edits.get(m, []):
        if raw.count(before.encode()) != (4 if before.startswith("simp [advance,") else 1):
            raise ValueError("port mismatch " + m)
        raw = raw.replace(before.encode(), after.encode())
    return raw


def sources():
    table = (HERE / "sources.tsv").read_bytes()
    check(digest(table) == MANIFEST, "upstream source table")
    rows = [line.split("\t") for line in table.decode().splitlines()]
    check(rows == sorted(rows) and len({m for m, _, _ in rows}) == len(rows), "source order")
    query = "".join(f"{INPUT}:{path}\n" for _, path, _ in rows).encode()
    batch = subprocess.check_output(["git", "cat-file", "--batch"], input=query, cwd=ROOT)
    pos, texts = 0, {}
    for m, path, pin in rows:
        end = batch.index(b"\n", pos)
        _, kind, size = batch[pos:end].split()
        pos = end + 1
        buf = batch[pos:pos + int(size)]
        pos += int(size) + 1
        f = ROOT / path
        check(kind == b"blob" and digest(buf) == pin and not f.is_symlink() and
              f.read_bytes() == buf, path)
        texts[m] = port(m, buf)
    check(pos == len(batch), "unconsumed Git output")
    check(fingerprint({m: digest(b) for m, b in texts.items()}) == BUILT, "compiled upstream files")
    local = {}
    for f in sorted(HERE.glob("*.lean")):
        check(not f.is_symlink() and re.fullmatch(r"[A-Z][A-Za-z0-9]*", f.stem), f.name)
        name = "WeightedTree." + f.stem
        check(name not in texts, "local shadow " + name)
        texts[name] = f.read_bytes()
        local[name] = digest(texts[name])
    print("Local", len(local), fingerprint(local))
    check(fingerprint(local) == LOCAL, "local proof digest")
    deps, libraries, queries = {}, set(), {}
    for m, buf in texts.items():
        text = re.sub(r"/-.*?-/|--[^\n]*", " ", buf.decode(), flags=re.S)
        deps[m] = []
        for imp in re.findall(r"^import (.+)$", text, re.M):
            if imp.startswith("Mathlib."):
                libraries.add(imp)
            else:
                check(imp in texts, "missing import " + imp)
                deps[m].append(imp)
        check(not re.search(r"\b(?:axiom|sorry|sorryAx|admit|unsafe|partial|native_decide)\b", text), m)
        # Some upstream queries occur inside their namespace.
        scope = ""
        queries[m] = []
        for line in text.splitlines():
            if line.startswith("namespace "):
                scope = line.split()[1] + "."
            if line.startswith("#print axioms "):
                name = line.split()[2]
                queries[m].append(name if name.startswith(("XuGap.", scope)) else scope + name)
        check(queries[m], "no queries in " + m)
        if m in local:
            check(re.findall(r"^namespace (.*)$", text, re.M) == ["XuGap.WeightedTree"], m)
            check(not re.search(r"^(?:#(?!print axioms )|set_option|attribute|opaque|macro|syntax|elab)", text, re.M), m)
            defs = re.findall(r"^(?:theorem|lemma|def|abbrev|structure|inductive|instance) (\S+)", text, re.M)
            check(queries[m] == ["XuGap.WeightedTree." + d for d in defs], "named coverage " + m)
    order = list(TopologicalSorter(deps).static_order())
    check(sorted(set(texts).difference(*deps.values())) == list(ROOTS), "root closure")
    names = [n for m in order for n in queries[m]]
    check(len(names) == len(set(names)), "duplicate named report")
    check(digest((HERE / "kernel.lean.in").read_bytes()) == KERNEL, "replay driver")
    print("Sources", len(rows), "upstream,", len(local), "local,", len(libraries), "library imports")
    print("Reports", len(names), "including", sum(len(queries[m]) for m in local), "local")
    return texts, order, sorted(libraries), queries, names


def reports(buf, expected, title):
    result, end = {}, 0
    for match in REPORT.finditer(buf):
        check(not buf[end:match.start()].strip(), "extra output " + title)
        name, group = match.groups()
        axioms = sorted(a.strip() for a in group.split(",")) if group else []
        check(set(axioms) <= ALLOWED and name not in result, "unexpected axiom or duplicate " + name)
        result[name] = axioms
        end = match.end()
    check(not buf[end:].strip() and list(result) == expected, "incorrect output " + title)
    return result


def invoke(stage, env, cmd, log):
    with log.open("w") as stream:
        result = subprocess.run(cmd, cwd=stage, env=env, stdout=stream, stderr=subprocess.STDOUT)
    if result.returncode:
        print(log.read_text()[-3000:])
        raise RuntimeError(f"exit {result.returncode}, see {log}")
    return log.read_text()


def audit(stage, args, inputs):
    texts, order, libs, queries, names = inputs
    lean = args.lean.resolve(strict=True)
    packages = args.project.resolve(strict=True) / ".lake/packages"
    check(subprocess.check_output([lean, "--githash"], text=True).strip() == LEAN, "Lean version")
    mathlib = packages / "mathlib"
    check(subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=mathlib,
                                  text=True).strip() == MATHLIB, "Mathlib revision")
    subprocess.run(["git", "diff", "--quiet", "HEAD", "--", "Mathlib", "Mathlib.lean"],
                   cwd=mathlib, check=True)
    roots = [p for p in sorted(packages.glob("*/.lake/build/lib/lean")) if p.is_dir()]
    check(mathlib / ".lake/build/lib/lean" in roots, "missing Mathlib build")
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_SYSROOT=str(lean.parent.parent),
               PATH=os.pathsep.join([str(lean.parent), os.environ["PATH"]]),
               LEAN_PATH=os.pathsep.join(map(str, [stage, *roots])))
    cmd = [lean, "-j1", "--trust=0", "-DwarningAsError=true", f"--root={stage}"]
    logs = stage / "reports"
    if args.out:
        stage.mkdir(parents=True, exist_ok=False)
        logs.mkdir()
    allowed = {module_path(m).with_suffix(".olean") for m in order}
    check(all(f.relative_to(stage) in allowed for f in stage.rglob("*.olean")), "extra object file")
    results = {}
    for index, m in enumerate(order):
        f = stage / module_path(m)
        obj = f.with_suffix(".olean")
        log = logs / (m + ".log")
        if args.out:
            f.parent.mkdir(exist_ok=True, parents=True)
            f.write_bytes(texts[m])
            print(index + 1, "/", len(order), m, flush=True)
            invoke(stage, env, [*cmd, "-o", obj, f], log)
        check(f.read_bytes() == texts[m] and obj.is_file(), m)
        results.update(reports(log.read_text(), queries[m], m))
    print("Individual", len(results), fingerprint(results), flush=True)
    joint = stage / "CheckAll.lean"
    joint.write_text("".join(f"import {m}\n" for m in ROOTS) +
                     "".join(f"#print axioms {n}\n" for n in names))
    buf = invoke(stage, env, [*cmd, joint], logs / "CheckAll.log")
    check(reports(buf, names, "joint") == results, "joint reading mismatch")
    print("Joint", len(results), fingerprint(results), flush=True)
    for filename, data in [("libraries", libs), ("modules", order), ("roots", names)]:
        (stage / (filename + ".txt")).write_text("".join(it + "\n" for it in data))
    driver = stage / "Kernel.lean"
    driver.write_bytes((HERE / "kernel.lean.in").read_bytes())
    out = invoke(stage, env, [*cmd, "--run", driver], logs / "Kernel.log")
    check(re.fullmatch(rf"Replayed {len(order)} modules, \d+ constants, {len(names)} named roots, "
                       r"skipped \d+ compiler-generated partial recursors\.\s*", out), "kernel replay")
    print(out.strip())


def main():
    ap = ArgumentParser(description=__doc__)
    choice = ap.add_mutually_exclusive_group(required=True)
    choice.add_argument("--sources-only", action="store_true")
    choice.add_argument("--out", type=Path, help="create empty private build directory")
    choice.add_argument("--audit-stage", type=Path, help="reuse one's own individual compilations")
    ap.add_argument("--lean", type=Path, help="Lean 4.32.0 executable")
    ap.add_argument("--project", type=Path, help="populated pinned Mathlib project")
    args = ap.parse_args()
    inputs = sources()
    if not args.sources_only:
        if not args.lean or not args.project:
            ap.error("a build requires --lean and --project")
        stage = (args.out or args.audit_stage).resolve()
        check(stage != ROOT and ROOT not in stage.parents, "place build outside checkout")
        audit(stage, args, inputs)


if __name__ == "__main__":
    main()
