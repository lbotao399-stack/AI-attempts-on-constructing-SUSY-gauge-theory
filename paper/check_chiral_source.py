#!/usr/bin/env python3
"""Rebuild the original SU(5) foundations and check them in two kernels.

  python3 -I -B paper/check_chiral_source.py DIRECTORY EXPORTER_SOURCE CHECKER

Use the three locations from verification.md. Only pinned package builds are
shared with the adjoint project. No ported YM or Paper modules are loaded
by the original proofs. --compare runs a separate process after both checks.
Use --analysis for the separate group of 14 analytic modules of §§120–123.
"""
import argparse
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_november import require
from check_release import import_graph, manifest
from source_replay import build, environment, export, isolated, names, ordered, replay

# The dependencies of the last file include the phase construction.
ENTRIES = ("YM.CF.Matter.Mass", "YM.CF.Lattice.Bare", "YM.CF.Reflect.Park")
REQUIRED = {
    "YM.CF.SU.no_mass", "YM.CF.ExTwo.quad_gen", "YM.CF.ExTwo.cubic_gen",
    "YM.CF.SU.Pair.full_laws", "YM.CF.SU.Pair.full_cong",
    "YM.CF.WilsonFrame.gap", "YM.CF.WilsonFrame.gw", "YM.CF.Lat.locality",
    "YM.CF.Lat.periodic_K", "YM.CF.Phase.orbit",
    "YM.CF.RP.crossing_nonnegative", "YM.CF.RP.covered", "YM.CF.RP.regulated",
}


ANALYSIS = "YM/CF/Vp929/Analysis/"
ANALYTIC_ROOTS = {"YM.CF.VolumeRate." + n for n in (
    "Posts.solve", "Posts.contract", "fix_holo", "slit_propagation",
    "integral_loss", "normal_subseq", "paid_points", "integrate_holo",
    "slopedStencil", "Pencilled.transfer", "strong_axis", "off_line")}


def run(root, source, binary, compare_port=False, *, analysis=False):
    original = root / "upstream"
    env = environment(root, original)
    pin = json.loads((HERE.parent / "formal/upstream.json").read_bytes())
    sources = manifest(original, pin["commit"])
    modules, graph = import_graph(original, sources, env)
    if analysis:
        chosen = {p for p in sources if p.startswith(ANALYSIS)}
        files = ordered(sources, graph, sorted(chosen))
        require(len(files) == 14 and set(files) == chosen, "analytic source closure changed")
        required = ANALYTIC_ROOTS
        expected = (74, 0, "4117b887fde4cde3b0162d13cdac3f2e3152eb4ca3187a2b63e20826f107ae93")
        counts = (52293, 1723)
    else:
        files = ordered(sources, graph, [modules[m] for m in ENTRIES])
        require(len(files) == 167, "source closure changed")
        for group in ("Matter", "Operator", "Lattice", "Cubes", "Fock", "Phase", "Reflect"):
            require(all(p in files for p in sources if p.startswith(f"YM/CF/{group}/")),
                    f"incomplete coverage of {group}")
        required = REQUIRED
        expected = (2659, 3, "866ee767d65fa30832fb3033dd0f354c78415bbae08c6561287e639f22413ff8")
        counts = (63800, 2042)
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        base = Path(tmp)
        env = isolated(base, root, original, env)
        build(base, original, env, files)
        goals = names(base, env, files, required, expected)
        replay(base, env, goals, files, *counts)
        export(base, env, goals, source, binary, original)
        if compare_port:
            from compare import compare
            compare(root, base, files)
        print("PASS the selected original SU(5) modules only. No continuum theorem was checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("directory", "exporter", "checker"):
        parser.add_argument(arg, type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--analysis", action="store_true",
                      help="rebuild the original analytic lemmas for the coupling and volume selection")
    mode.add_argument("--compare", action="store_true",
                      help="after both replays compare the adjoint proof terms to these objects")
    a = parser.parse_args()
    run(a.directory.resolve(), a.exporter.resolve(), a.checker.resolve(), a.compare,
        analysis=a.analysis)
