#!/usr/bin/env python3
"""Verify the November QCD inputs. Replay selected proofs in two kernels.

  python3 -I -B paper/check_qcd.py QCD
  python3 -I -B paper/check_qcd.py QCD DIRECTORY EXPORTER_SOURCE CHECKER [--finite | --target]

Use the repository, commit and tools in qcd.md. The first command only
reads the manifests and the Lean import headers. By default the second
checks the mass fit. --finite checks Wilson reflection and the two
checkerboard proofs. --target checks the public reference plus the
implications of its hypotheses. Never build Challenge.
"""
import argparse
import json
import os
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_november import pinned, require
from check_release import closure, import_graph, sha
from source_replay import build, environment, export, isolated, names, ordered, replay

COMMIT = "53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7"
REFERENCE = "6a98f62012d4b760e7ef10a72ed05de8539dbcc5859a5a7567654186de635b5f"
SUBMISSION = "8f0c453cf4c389821a15f8151657bedb2999b8e9fdc54af43d872eb2b4b876ba"
SOURCES = ("YM.MassiveCompletion.SixFit", "YM.MassiveCompletion.PCACReadout")
ROOTS = {
    SOURCES[0]: ("YM.MassiveCompletion.SixFit.Squares",
                 "exact_fit fit unique near"),
    SOURCES[1]: ("YM.Massive.PCAC.Readout",
                 "pairRead_symm fit_unique estimate_error positive_injective relative_ratio "
                 "accumulate fit_limit_of_relative_defects fit_limit_of_accumulated_defects"),
}

FINITE = ("YM.Massive.Finite.Strict", "YM.TorusPCAC.Finite.CheckerPressure")
REQUIRED = {
    "YM.QCD.Lat.Cut.real_nn", "YM.QCD.RP.raw_positive",
    "YM.Massive.Regulator.raw_reflection", "YM.Massive.Regulator.schwarz",
    "YM.Massive.Chess.Array.tiles", "YM.Massive.Saturate.minor_value",
    "YM.Massive.Checker.lower", "YM.Massive.Checker.nonzero",
    "YM.TorusPCAC.Finite.Link.normalize_positive", "YM.TorusPCAC.Finite.bare_comparison",
    "YM.TorusPCAC.Finite.real_normalization",
}


def inventory(base, manifest, digest):
    data = manifest.read_bytes()
    require(sha(data) == digest, f"wrong manifest: {manifest}")
    entries = {}
    for line in data.decode().splitlines():
        sig, name = line.split("  ")
        path = base / name
        require(name not in entries and path.resolve() == path and path.is_relative_to(base)
                and sha(path.read_bytes()) == sig, f"invalid or changed input: {name}")
        entries[name] = sig
    paths = {p for p in base.rglob("*") if p.is_file()} - {manifest}
    require(paths == {base / name for name in entries}, f"inventory differs: {base}")
    return entries


def archive(base, env):
    pinned(base, COMMIT)
    comp = base / "comparator"
    frozen = comp / "frozen"
    proof = base / "proof"
    ref = inventory(frozen, frozen / "reference.sha256", REFERENCE)
    sub = inventory(proof, comp / "submission-inputs.sha256", SUBMISSION)
    common = {n.removeprefix("reference/"): v for n, v in ref.items() if n.startswith("reference/")}
    require(len(ref) == 222 and len(sub) == 7597 and len(common) == 220 and
            common.items() <= sub.items(), "reference and submission differ")
    require(sha((comp / "Solution.lean").read_bytes()) ==
            "f16b71904e9704874501692dfa36c4b29333278ae970c6af951f6f5f908b893f", "changed import")
    cfg = json.loads((frozen / "comparator.json").read_text())
    require(cfg["theorem_names"] == ["YM.Massive.interacting_six"] and
            cfg["permitted_axioms"] == ["propext", "Classical.choice", "Quot.sound"] and
            cfg["challenge_module"] == "Challenge" and cfg["solution_module"] == "Solution",
            "different challenge")
    print(f"PASS {len(ref)} reference and {len(sub)} submitted inputs, {len(common)} identical", flush=True)
    _, edges = import_graph(proof, (n for n in sub if n.endswith(".lean")), env)
    target = closure(edges, "YM/Massive/Target/Statement.lean")
    result = closure(edges, "YM/Plata/Massive.lean")
    small = closure(edges, "YM/MassiveCompletion/PCACReadout.lean")
    require(target == {n for n in common if n.endswith(".lean")} and result == edges.keys(),
            "reference or submitted import closure differs")
    require(small == {n.replace(".", "/")+".lean" for n in SOURCES}, "mass fit imports changed")
    require("Challenge.lean" not in result and "YM/Affina/Fit.lean" in result, "wrong proof graph")
    print(f"PASS {len(target)} target and {len(result)} solution modules. "
          f"The mass fit uses {len(small)} project modules.", flush=True)
    return sub, edges


def reference(base, work, clean, manifest, edges):
    """Read the question as stated, without the placeholder or the solution.

    Statement.lean introduces definitions and no public theorem. It enters
    the kernel closure through the type of QcdTarget.consequences.
    """
    statement = "YM.Massive.Target.Statement"
    files = ordered(manifest, edges, [statement.replace(".", "/") + ".lean"])
    extra = ordered(manifest, edges, [m.replace(".", "/") + ".lean" for m in SOURCES])
    require(len(files) == 217 and len(extra) == 2 and not files.keys() & extra.keys(),
            "changed target or estimator closure")
    frozen = base / "comparator/frozen/reference"
    build(work, frozen, clean, files)
    expected = (4265, 15, "dc6a28a7e724f5fb99afc4d393b7fde04ffa4001c5ca8cef7278290f63b0c753")
    required = {"YM.Massive.Signals." + n for n in (
        "Masses.fitted", "Masses.distinct", "Read.axialPaid", "Read.polarPaid", "PCAC.axialCross",
        "Pair.trueA", "Pair.trueV", "Pair.pcac", "Pair.vector")}
    build(work, base / "proof", clean, extra)
    build(work, HERE, clean, {n: sha((HERE / n).read_bytes())
                              for n in ("QcdFit.lean", "QcdTarget.lean")})
    supplements = [("QcdTarget", "QcdTarget." + n) for n in
                   ("same_loss", "numerical", "estimates", "identities", "consequences")]
    goals = names(work, clean, files, required, expected, no_theorems={statement},
                  supplements=supplements)
    replay(work, clean, goals, {**files, **extra}, 76817, 2292)
    return goals


def run(base, root, source, binary, finite, target):
    proof = base / "proof"
    env = environment(root, proof)
    manifest, edges = archive(base, env)
    if target:
        with tempfile.TemporaryDirectory(dir=root) as directory:
            work = Path(directory)
            clean = isolated(work, root, proof, env)
            goals = reference(base, work, clean, manifest, edges)
            export(work, clean, goals, source, binary, proof)
        print("PASS QCD reference and conditional deductions only. No proof of interacting_six.")
        return
    entries = FINITE if finite else SOURCES
    files = ordered(manifest, edges, [m.replace(".", "/") + ".lean" for m in entries])
    require(len(files) == (78 if finite else 2), "source closure changed")
    with tempfile.TemporaryDirectory(dir=root) as directory:
        work = Path(directory)
        clean = isolated(work, root, proof, env)
        build(work, proof, clean, files)
        if finite:
            expected = (1506, 6, "d1cd01b2752c8b8b975cac99863da867a04b0bc34a5fbc85a6f87baefa624a21")
            goals = names(work, clean, files, REQUIRED, expected)
            counts = (54843, 1806)
        else:
            build(work, HERE, clean, {"QcdFit.lean": sha((HERE / "QcdFit.lean").read_bytes())})
            goals = [(m, f"{ns}.{n}") for m, (ns, group) in ROOTS.items() for n in group.split()]
            goals.extend(("QcdFit", "QcdFit." + n) for n in
                         ("stability", "ratios", "loss", "calibration", "one_flavor"))
            counts = (15322, 588)
        replay(work, clean, goals, files, *counts)
        export(work, clean, goals, source, binary, proof)
        print("PASS selected QCD proofs only. No claim about interacting_six.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("qcd", type=Path)
    parser.add_argument("tools", type=Path, nargs="*", metavar="PATH")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--target", action="store_true",
                      help="compare the two mass identities with the frozen QCD target")
    mode.add_argument("--finite", action="store_true",
                      help="instead replay the Wilson regulator and checkerboard proofs")
    a = parser.parse_args()
    if len(a.tools) not in (0, 3) or (a.finite or a.target) and not a.tools:
        parser.error("the replay requires DIRECTORY EXPORTER_SOURCE CHECKER")
    base = a.qcd.resolve()
    if a.tools:
        run(base, *(p.resolve() for p in a.tools), a.finite, a.target)
    else:
        archive(base, dict(os.environ, LEAN_NUM_THREADS=os.environ.get("THREADS", "1"),
                           LEAN_ABORT_ON_PANIC="1"))
