"""Independent verification in Lean 4.19.0. See README.md for the inputs."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from replay import pinned_text, replay
from roster import difference

RESEARCH = HERE.parent
BASE = RESEARCH / "overlap_fixed_words_20261231"
SOURCE = "c9ddd02cc77bfea2882d6b08775b689cc31b9b5f77de3b441c1a8123d25a55d4"
VALID = {"propext", "Classical.choice", "Quot.sound"}


def audit(name, expected, out):
    found = {n: sorted(x.strip() for x in a.split(",")) for n, a in
             re.findall(r"^'(\S+)' depends on axioms: \[([^\]]+)\]$", out, re.M)}
    found.update((n, []) for n in re.findall(r"^'(\S+)' does not depend on any axioms$", out, re.M))
    if (set(found) != set(expected) or any(set(a) - VALID for a in found.values())
            or "sorryAx" in out or "warning:" in out):
        raise ValueError(f"axiom check failed: {name}\n{out[-2000:]}")
    return found


def expose(src, stage):
    # Require a combined tree with sources next to the objects. Only the pinned
    # modules get symlinks in the empty stage, never an old packet object.
    modules = {}
    for p in sorted(src.rglob("*.lean")):
        m = ".".join(p.relative_to(src).with_suffix("").parts)
        if m.split(".")[0] in ("IndexRoot", "PressureDrift", "SignedPressure", "PressureWindow", "SelectedVacua", "NativeStages", "NativeWindow", "NativeDelay", "NativeBound", "NativeFlow", "VisibleFlow", "LevelFlow", "ReadingFit", "ColumnTwist", "WeightTurn", "NullTwist", "LatticeLinks", "IndexFour", "AffineLinks", "SplitIndex", "WilsonCompare", "IndexTransport", "OddVacuum", "OrderedIndex", "LatticeCharacter", "FrameRotations", "ChiralAlignment", "AxialCurrent", "TraceSpin", "MassScalar", "ChargedWave", "SparseRunning", "PressureRatio", "VacuumShare", "TrialShift", "RealSlopes", "FirstPeriod", "MagneticVacuum", "PeriodicTests", "FixedWords", "ChargeSquare", "SlopeSelection", "LatticeSymm", "Joint", "Scope"):
            continue
        if m in modules or not p.with_suffix(".olean").is_file():
            raise ValueError(f"bad shared input {m}")
        modules[m] = sha256(p.read_bytes()).hexdigest()
        target = (stage / p.relative_to(src)).with_suffix(".olean")
        target.parent.mkdir(exist_ok=True, parents=True)
        target.symlink_to(p.with_suffix(".olean"))
    stamp = sha256("".join(f"{m}\t{modules[m]}\n" for m in sorted(modules)).encode()).hexdigest()
    if len(modules) != 3065 or stamp != SOURCE:
        raise ValueError(f"wrong upstream sources {len(modules)} {stamp}")
    print(f"PASS {len(modules)} input modules {stamp}", flush=True)
    return set(modules)


def expose_packet(src, stage, label, folder, digest, count):
    manifest = pinned_text(RESEARCH / folder / "MODULES.sha256", digest)
    entries = dict(row.split(maxsplit=1)[::-1] for row in manifest.splitlines())
    names = set()
    for key, expected in entries.items():
        path = src / key
        if sha256(path.read_bytes()).hexdigest() != expected:
            raise ValueError(f"{label} build mismatch: {key}")
        if path.suffix == ".lean":
            if (RESEARCH / folder / key).read_bytes() != path.read_bytes():
                raise ValueError(f"{label} source changed: {key}")
            names.add(label + "." + path.stem)
        else:
            (stage / key).parent.mkdir(exist_ok=True)
            (stage / key).symlink_to(path)
    if len(names) != count or len(entries) != 2 * count:
        raise ValueError(f"incomplete {label} manifest")
    print(f"PASS {count} {label} source and object pairs", flush=True)
    return names


def expose_trial(src, stage):
    rows = pinned_text(RESEARCH / "overlap_trial_shift_20261231/TRIAL.tsv",
                       "4e5ce44a50afa70b593da7363fe9fec13b2ee1904aa52aab99c5c19673ad5463")
    names = set()
    for row in rows.splitlines():
        m, h, obj, file = row.split()
        key = Path(m.replace(".", "/"))
        pinned_text(RESEARCH.parent.parent / file, h)
        pinned_text(src / key.with_suffix(".lean"), h)
        path = src / key.with_suffix(".olean")
        if sha256(path.read_bytes()).hexdigest() != obj:
            raise ValueError(f"wrong trial input {m}")
        dest = stage / key.with_suffix(".olean")
        dest.parent.mkdir(exist_ok=True, parents=True)
        dest.symlink_to(path)
        names.add(m)
    if len(names) != 133:
        raise ValueError("incomplete trial manifest")
    print(f"PASS {len(names)} original fit and local reset modules", flush=True)
    return names


def expose_finite(src, stage):
    table = pinned_text(RESEARCH / "overlap_ordered_index_20270101/FINITE.tsv",
                        "1de7f457026e069952606b68f906a41e149a3949e9281f25277a9715e2b28943")
    names = set()
    for row in table.splitlines():
        m, source, obj, rel = row.split("\t")
        key = Path(m.replace(".", "/"))
        pinned_text(RESEARCH.parent.parent / rel, source)
        pinned_text(src / key.with_suffix(".lean"), source)
        p = src / key.with_suffix(".olean")
        if sha256(p.read_bytes()).hexdigest() != obj:
            raise ValueError(f"wrong finite object {m}")
        target = stage / key.with_suffix(".olean")
        target.parent.mkdir(exist_ok=True, parents=True)
        target.symlink_to(p)
        names.add(m)
    if len(names) != 465:
        raise ValueError("incomplete finite input")
    print("PASS 465 finite sources and objects", flush=True)
    return names


def expose_four(src, stage, lean, libraries):
    """Use the original IndexFour sources. Build a missing tree in the requested new directory."""
    folder = RESEARCH / "overlap_index_four_copies_20270101"
    order = ("Statements Compared Section Sums FrameNorm Edge Weight Cube Count "
             "InterCore InterBasis InterColour Inter PairProof Main").split()
    lock = pinned_text(HERE / "FOUR.sha256", "c2f580758f60d0fd7cb93b2de260e7cd8378a81bc097562ab3d58a8a109e7f78")
    hashes = {p: h for h, p in (line.split() for line in lock.splitlines())}
    if set(hashes) != {f"IndexFour/{m}.{ext}" for m in order for ext in ("lean", "olean")}:
        raise ValueError("unexpected IndexFour file set")
    fresh = not src.exists()
    if fresh:
        src.mkdir()
        (src / "IndexFour").mkdir()
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
    env.update(LEAN_PATH=os.pathsep.join(map(str, [src, stage, *libraries])), LEAN_NUM_THREADS="1")
    for m in order:
        file, obj = (f"IndexFour/{m}.{ext}" for ext in ("lean", "olean"))
        data = pinned_text(folder / file, hashes[file])
        if fresh:
            (src / file).write_text(data)
            subprocess.run([lean, "-j1", "--trust=0", "-DwarningAsError=true", "-o", obj, file],
                           env=env, cwd=src, check=True)
        pinned_text(src / file, hashes[file])
        if sha256((src / obj).read_bytes()).hexdigest() != hashes[obj]:
            raise ValueError(f"IndexFour object mismatch: {obj}")
        (stage / obj).parent.mkdir(exist_ok=True)
        (stage / obj).symlink_to(src / obj)
    print("PASS 15 IndexFour source and object pairs")
    return {"IndexFour." + m for m in order}


def validate(args, stage):
    lean = Path(subprocess.check_output([args.lean, "--print-prefix"], text=True).strip()) / "bin/lean"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.19.0," not in version or "6caaee842e94" not in version:
        raise ValueError(version)
    print(version)
    project = RESEARCH / "mass_gap_formal_20261227"
    pinned_text(project / "lean-toolchain", "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea")
    lake = json.loads(pinned_text(project / "lake-manifest.json",
                                 "ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936"))
    libraries = [p.resolve() for t in lake["packages"]
                 if (p := project / ".lake/packages" / t["name"] / ".lake/build/lib/lean").is_dir()]
    modules = expose(args.objects.resolve(), stage)
    modules |= expose_packet(args.selection.resolve(), stage, "SlopeSelection", "overlap_energy_selection_20261231",
                             "c34d0cd23179c3c78be3be47e6e2ef760766305e82066435c1826e9c169272a5", 53)
    modules |= expose_packet(args.square.resolve(), stage, "ChargeSquare", "overlap_charge_square_20261231",
                             "e5d6c73b39dff4eeff492fea88351f04e8f6a8937f5c72da6b00f6e8c934268e", 22)
    modules |= expose_packet(args.words.resolve(), stage, "FixedWords", BASE.name,
                             "d9775b55c21feb4a0365e807deb4ab6dc4423563b334dc64f7de32f738f866fb", 47)
    modules |= expose_packet(args.periodic.resolve(), stage, "PeriodicTests", "overlap_periodic_tests_20261231",
                             "22bc168269186993a256d6b7184efcb6af4d66aeb28cafbcb411bde43696d948", 23)
    modules |= expose_packet(args.magnetic.resolve(), stage, "MagneticVacuum", "overlap_magnetic_vacuum_20261231",
                             "ca3131d7639c679d9e402fb1d091f787176daea3433a66dc93c88f5654028486", 31)
    modules |= expose_packet(args.first.resolve(), stage, "FirstPeriod", "overlap_first_period_20261231",
                             "760378c6e96f57591c11dee68bd21f5d092f92c354e4e034dbc2d3c62b36dd76", 20)
    modules |= expose_packet(args.slopes.resolve(), stage, "RealSlopes", "overlap_real_slopes_20261231",
                             "56e7b239f4eac7785bd0d04b4a85c9ff681a78df5b9d99108f9a8532f03947d4", 31)
    modules |= expose_packet(args.matching.resolve(), stage, "TrialShift", "overlap_trial_shift_20261231",
                             "499a0eac072a2194d9709c776d45c9ce6f1986df3ae2ad28e75bf6eea7d4e9ae", 41)
    modules |= expose_packet(args.share.resolve(), stage, "VacuumShare", "overlap_vacuum_share_20261231",
                             "b68d6f21433fa434a3443c0336a96283f8791e10ffe916293bbe6beb27e37d3c", 32)
    modules |= expose_packet(args.pressure.resolve(), stage, "PressureRatio", "overlap_pressure_ratio_20261231",
                             "6d98ad7a91d632918c489a322589306b5220cfbd5c22823354aeb25ecd427d2f", 36)
    modules |= expose_packet(args.running.resolve(), stage, "SparseRunning", "overlap_sparse_running_20261231",
                             "2e33db2cf8cdc263585313e59d4c022a4e69cd2746472c71700ddde7a1a36c92", 45)
    modules |= expose_packet(args.wave.resolve(), stage, "ChargedWave", "overlap_charged_wave_20261231",
                             "2942472767ec8ff7acee76e251fadf74d32a3ed1e5d2e32409ecfc78194a9b8b", 42)
    modules |= expose_packet(args.scalar.resolve(), stage, "MassScalar", "overlap_mass_scalar_20270101",
                             "d49684087b74c146df08dff423a29f7781b651b5db1d3b0dff2da90bdc891202", 25)
    modules |= expose_packet(args.trace.resolve(), stage, "TraceSpin", "overlap_trace_spin_20270101",
                             "d436c38e365553971a89479cc47358a7b479026aa94d13db794cadcfd0e940b3", 23)
    modules |= expose_packet(args.axial.resolve(), stage, "AxialCurrent", "overlap_axial_current_20270101",
                             "6e884cd4cddfd6384bcc45636a7593587b1d70da146b9b0e3807b38dca4a6e63", 32)
    modules |= expose_packet(args.alignment.resolve(), stage, "ChiralAlignment", "overlap_chiral_alignment_20270101",
                             "f78db59025c05ea398fde1eea1c125d8d189c7b66d3b7541e421958fe625acf2", 42)
    modules |= expose_packet(args.frame.resolve(), stage, "FrameRotations", "overlap_frame_rotations_20270101",
                             "4752d4722785aeb05d076c959e3b8166950adf2766a52fe9ceb5968d42225924", 55)
    modules |= expose_packet(args.symmetry.resolve(), stage, "LatticeSymm", "overlap_lattice_symmetries_20261231",
                             "cf3827ef9d9c3c4c98ebadc89f163cd5b20d3e5e2be79a8cc6a8483ac4d87165", 17)
    modules |= expose_trial(args.trial.resolve(), stage)
    modules |= expose_packet(args.character.resolve(), stage, "LatticeCharacter", "overlap_lattice_character_20270101",
                             "235afd904cb259925a7e2683ca2b71e304ddc1ab31f609a9a9f53dd7dbb3c5fe", 55)
    modules |= expose_finite(args.finite.resolve(), stage)
    modules |= expose_packet(args.index.resolve(), stage, "OrderedIndex", "overlap_ordered_index_20270101",
                             "d95930f1d0b0efbf3c4dd67471c9b8673c8658a1a8ee871c5c9c1fdfa0f5f2a5", 52)
    modules |= expose_packet(args.spin.resolve(), stage, "IndexTransport", "overlap_index_transport_20270101",
                             "17ac8250c12d26bed8a4e956bbe7298a720ffb15e710cab3263d2af1ea0a7fbe", 16)
    modules |= expose_packet(args.comparison.resolve(), stage, "WilsonCompare", "overlap_wilson_comparison_20270101",
                             "d25288595f858ea3205dae4b82ea81592b4797293a4d0cab3e8fe7784f6307d2", 19)
    modules |= expose_packet(args.split.resolve(), stage, "SplitIndex", "overlap_split_index_20270101",
                             "2d10a6f8d87c0191f3ba196feefdc8e80f2fb62091130af75e1404baa774bb71", 19)
    modules |= expose_packet(args.affine.resolve(), stage, "AffineLinks", "overlap_affine_links_20270101",
                             "d3ec2d709be734df66cb189d471ffa7cba726e882adc302d99881c94d6ede690", 11)
    modules |= expose_four(args.four.resolve(), stage, lean, libraries)
    modules |= expose_packet(args.links.resolve(), stage, "LatticeLinks", "overlap_lattice_links_20270101",
                             "552f86227444a4b6831acca7b01ec2f11a128f0a1293af9b7c66534c9f78824a", 19)
    modules |= expose_packet(args.twist.resolve(), stage, "NullTwist", "overlap_null_twist_20270101",
                             "6be714122a76ff99c384c38f6dbbf190720d7d75c8a9a9dc08857d650af36855", 39)
    modules |= expose_packet(args.weight.resolve(), stage, "WeightTurn", "overlap_weight_turn_20270101",
                             "ad6098bee5f7a2a2d16bc608a4d19ee3d496b62aadc75030ca358f252defc999", 53)
    modules |= expose_packet(args.columns.resolve(), stage, "ColumnTwist", "overlap_column_twist_20270101",
                             "61f0a75908df138ad81bcea874244b78a4ca1270c2a70dacf7a3f81dd37c5fe8", 60)
    modules |= expose_packet(args.readings.resolve(), stage, "ReadingFit", "overlap_reading_fit_20270101",
                             "70de5857c72f5ec5464b6cc1351b0cf287a35be5bba57d4d339d7b294b6ebfbc", 71)
    modules |= expose_packet(args.flow.resolve(), stage, "LevelFlow", "overlap_level_flow_20270101",
                             "e5f9af34605217ae6ae86ba33aeb22aace36e31d04efd9b083fdd6824cf0a510", 37)
    modules |= expose_packet(args.visible.resolve(), stage, "VisibleFlow", "overlap_visible_flow_20270101",
                             "0e6428f1c9e799b38b042deca6d8ea45b56769aa2d28c880d572c3ea50f8ad8f", 31)
    modules |= expose_packet(args.native.resolve(), stage, "NativeFlow", "overlap_native_flow_20270101",
                             "86fce0c5601798cbdd5d0be2a8cbcc8255fcc3d90c42aa76c85d579c3f6c689e", 28)
    modules |= expose_packet(args.bounds.resolve(), stage, "NativeBound", "overlap_native_bound_20270101",
                             "06765d0cb5e446bf0c9b2131d7c5658b2f95c8b105d760c6e14d7957af65362b", 33)
    modules |= expose_packet(args.delay.resolve(), stage, "NativeDelay", "overlap_native_delay_20270101",
                             "dfec30c3c273d9207541b9e7f11579ddfb11066d2d28717faddcd39b22c2db7a", 31)
    modules |= expose_packet(args.windows.resolve(), stage, "NativeWindow", "overlap_native_window_20270101",
                             "b1daacda665b5eafaaa0a7e7f4120a982736ce8a123f4d741569502302f7b896", 26)
    text = pinned_text(RESEARCH / "overlap_level_flow_20270101/INDEX.sha256",
                       "d636ae52522aa0721fe4f513a55a098aa41ccb343a52f266d9370eee99e13a43")
    locks = {p: h for h, p in (line.split() for line in text.splitlines())}
    index = args.index_root.resolve()
    (stage / "IndexRoot").mkdir()
    for m in ("Clause", "Inputs", "Final"):
        src, obj = f"IndexRoot/{m}.lean", f"IndexRoot/{m}.olean"
        pinned_text(RESEARCH / "lattice_gap_index_root_20270101" / src, locks[src])
        pinned_text(index / src, locks[src])
        (stage / obj).symlink_to(index / obj)
        if sha256((stage / obj).read_bytes()).hexdigest() != locks[obj]:
            raise ValueError(f"IndexRoot object mismatch {m}")
        modules.add(f"IndexRoot.{m}")
    print("PASS three pinned IndexRoot modules")
    modules |= expose_packet(args.stages.resolve(), stage, "NativeStages", "overlap_native_stages_20270101",
                             "ca3fd71e6aee9af85c09d515139a3207372cc0d78dab5902fe513c7bbab04b42", 29)
    modules |= expose_packet(args.vacua.resolve(), stage, "SelectedVacua", "overlap_selected_vacua_20270101",
                             "9f75b5bfc01552a694ca41601705a2a53534112dea5b4965099f4b6a65f55bee", 33)
    modules |= expose_packet(args.interval.resolve(), stage, "PressureWindow", "overlap_pressure_window_20270101",
                             "b0bfff4b23118b16c1df2ec8a7d2c1efc3e4f29edef97b3ae9a714a01baccdf2", 20)
    modules |= expose_packet(args.signed.resolve(), stage, "SignedPressure", "overlap_signed_pressure_20270101",
                             "41a72fa18000d45cd534bcbb90255f1bf1848e8e9a2edd747f4f5dc3660ade94", 23)
    if len(modules) != 5003:
        raise ValueError(f"wrong union cardinality {len(modules)}")
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
    env.update(LEAN_PATH=os.pathsep.join(map(str, [stage, *libraries])), LEAN_NUM_THREADS="1")
    local, roots, deps = {}, {}, {}
    for src in sorted((HERE / "PressureDrift").glob("*.lean")):
        module = "PressureDrift." + src.stem
        data = src.read_text()
        dst = stage / "PressureDrift" / src.name
        dst.parent.mkdir(exist_ok=True)
        shutil.copyfile(src, dst)
        local[module] = dst.relative_to(stage)
        ns = "PressureDrift"
        roots[module] = [ns + "." + n for n in re.findall(r"^theorem (\S+)", data, re.M)]
        deps[module] = {n for n in re.findall(r"^import (\S+)", data, re.M)
                        if not n.startswith("Mathlib.")} - modules
    if set().union(*deps.values()) - local.keys():
        raise ValueError("unknown imports")
    count = sum(map(len, roots.values()))
    if (len(local), count) != (26, 49):
        raise ValueError("unexpected scope")

    def compile_one(name):
        path = local[name]
        command = [lean, "-j1", "--trust=0", "-DwarningAsError=true", "-o", path.with_suffix(".olean"), path]
        run = subprocess.run(command, cwd=stage, env=env, text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT)
        (stage / (name + ".log")).write_text(run.stdout)
        if run.returncode:
            raise ValueError(f"{name}\n{run.stdout[-3000:]}")
        return audit(name, roots[name], run.stdout)

    graph = TopologicalSorter(deps)
    graph.prepare()
    individual = {}
    with ThreadPoolExecutor(args.jobs) as pool:
        while graph.is_active():
            names = graph.get_ready()
            for name, report in zip(names, pool.map(compile_one, names)):
                individual.update(report)
                graph.done(name)
                print("checked", name, len(report), flush=True)
    if len(individual) != count:
        raise ValueError("duplicate theorem")
    joint = "".join(f"import {m}\n" for m in sorted(local))
    joint += "".join(f"#print axioms {n}\n" for n in sorted(individual))
    (stage / "Joint.lean").write_text(joint)
    (stage / "Scope.lean").write_text((HERE / "Audit.lean.in").read_text())
    local.update(Joint=Path("Joint.lean"), Scope=Path("Scope.lean"))
    roots.update(Joint=sorted(individual), Scope=[])
    if compile_one("Joint") != individual:
        raise ValueError("individual and joint axiom reports differ")
    print(f"PASS {count} individual and joint reports")
    compile_one("Scope")
    difference((stage / "Scope.log").read_text(), RESEARCH)
    (stage / "axioms.json").write_text(json.dumps(individual, sort_keys=True, indent=2) + "\n")
    print("axioms", sorted({x for a in individual.values() for x in a}), flush=True)
    replay(RESEARCH, lean, libraries, stage, modules | local.keys(), individual)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--objects", type=Path, required=True)
    cli.add_argument("--spin", type=Path, required=True, help="verified #2805 source and object tree")
    cli.add_argument("--comparison", type=Path, required=True, help="verified #2808 source and object tree")
    cli.add_argument("--split", type=Path, required=True, help="verified #2810 source and object tree")
    cli.add_argument("--four", type=Path, required=True, help="verified #2811 tree or new build path")
    cli.add_argument("--affine", type=Path, required=True, help="verified #2813 source and object tree")
    cli.add_argument("--links", type=Path, required=True, help="verified 2815 source and object tree")
    cli.add_argument("--twist", type=Path, required=True, help="verified 2820 source and object tree")
    cli.add_argument("--weight", type=Path, required=True, help="verified 2822 source and object tree")
    cli.add_argument("--columns", type=Path, required=True, help="verified 2825 source and object tree")
    cli.add_argument("--readings", type=Path, required=True, help="verified 2829 source and object tree")
    cli.add_argument("--flow", type=Path, required=True, help="verified 2831 source and object tree")
    cli.add_argument("--visible", type=Path, required=True, help="verified 2833 source and object tree")
    cli.add_argument("--native", type=Path, required=True, help="verified 2838 source and object tree")
    cli.add_argument("--bounds", type=Path, required=True, help="verified 2840 source and object tree")
    cli.add_argument("--delay", type=Path, required=True, help="verified 2842 source and object tree")
    cli.add_argument("--index-root", type=Path, required=True, help="verified #2823 tree")
    cli.add_argument("--windows", type=Path, required=True, help="verified 2843 source and object tree")
    cli.add_argument("--stages", type=Path, required=True, help="verified 2844 source and object tree")
    cli.add_argument("--vacua", type=Path, required=True, help="verified 2845 source and object tree")
    cli.add_argument("--signed", type=Path, required=True, help="verified 2850 source and object tree")
    cli.add_argument("--interval", type=Path, required=True, help="verified 2847 source and object tree")
    cli.add_argument("--out", type=Path, help="new evidence directory")
    cli.add_argument("--lean", default="lean")
    cli.add_argument("--selection", type=Path, required=True, help="verified #2368 source and object tree")
    cli.add_argument("--square", type=Path, required=True, help="verified #2414 source and object tree")
    cli.add_argument("--words", type=Path, required=True, help="verified #2463 source and object tree")
    cli.add_argument("--magnetic", type=Path, required=True, help="verified #2528 source and object tree")
    cli.add_argument("--periodic", type=Path, required=True, help="verified #2510 source and object tree")
    cli.add_argument("--first", type=Path, required=True, help="verified #2545 source and object tree")
    cli.add_argument("--slopes", type=Path, required=True, help="verified #2558 source and object tree")
    cli.add_argument("--matching", type=Path, required=True, help="verified #2591 source and object tree")
    cli.add_argument("--share", type=Path, required=True, help="verified #2620 source and object tree")
    cli.add_argument("--running", type=Path, required=True, help="verified #2673 source and object tree")
    cli.add_argument("--pressure", type=Path, required=True, help="verified #2651 source and object tree")
    cli.add_argument("--wave", type=Path, required=True, help="verified #2691 source and object tree")
    cli.add_argument("--trace", type=Path, required=True, help="verified #2732 source and object tree")
    cli.add_argument("--character", type=Path, required=True, help="verified #2780 source and object tree")
    cli.add_argument("--index", type=Path, required=True, help="verified #2789 source and object tree")
    cli.add_argument("--finite", type=Path, required=True, help="FINITE.tsv source and object tree")
    cli.add_argument("--frame", type=Path, required=True, help="verified #2771 source and object tree")
    cli.add_argument("--alignment", type=Path, required=True, help="verified #2758 source and object tree")
    cli.add_argument("--axial", type=Path, required=True, help="verified #2746 source and object tree")
    cli.add_argument("--symmetry", type=Path, required=True, help="verified LatticeSymm source and object tree")
    cli.add_argument("--scalar", type=Path, required=True, help="verified #2718 source and object tree")
    cli.add_argument("--trial", type=Path, required=True, help="verified #2591 TRIAL.tsv tree")
    cli.add_argument("--jobs", type=int, default=2)
    opt = cli.parse_args()
    if opt.out:
        opt.out.mkdir(parents=True, exist_ok=False)
        validate(opt, opt.out.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="pressure-drift-") as tmp:
            validate(opt, Path(tmp).resolve())
