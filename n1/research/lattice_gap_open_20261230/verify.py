"""Compile the root theorems and their dependencies from source. Check the axioms and list the open leaves.  Python >= 3.9, Lean 4.19.0.

    python3 n1/research/lattice_gap_open_20261230/verify.py --objects DIR [--jobs 8] [--lean LEAN] [--library DIR ...]

DIR holds the compiled modules of `n1/research/gap_of_theory_20261227/verify.py --out DIR`; those objects are taken as
given. All other modules (LatticeGap, LatticeDag, the packages with the proofs of the leaves, upstream's) are compiled again with
`--trust=0`. Then the script checks that the conclusion of both theorems is `LatticeGap.Final`, that the open leaves are those of `open.txt`,
that the conditions inside the data types are those of `conditions.txt` (the kind of each is a judgement, Lean does not check it), and the axioms.
`open.txt` lists the leaves of `NativeStages.final_of_open_stages`. At gluino mass 0, `NativeStages.final_of_massless_stages` drops
`MassComparisonO` and takes only the clause `zero` of the contact estimate. The third column of `open.txt` names the proposition in the older roots: since #2844 `reflectionPositive`
and `contact` ask for theirs only from a period that may depend on the weight of the labels. The script compares the first two columns; the file is unchanged because #2844 pins it.
`LatticeOpen/Selected.lean` compares these roots with those of `IndexRoot`, these with those of `LatticeCharacter`, these with those of `FrameRotations`, these with those of `AxialCurrent`, these with those of `TraceSpin`, these with those of `ChargedWave`, these with those of `SparseRunning`, these with those of `VacuumShare`, the latter with those of `RealSlopes`, and these and their weaker forms with `LatticeOpen.final_of_open` and
`LatticeOpen.final_of_massless`. The estimates omit `growth` (#2368). The programme omits `rSquareHalf` (#2414)
and `filledCells`, and the contact estimate is `ContactIsLowerN` (#2463). `Pointwise` replaces `PeriodicEstimate` (#2510),
`Signal` replaces `TwistedPair` (#2528), `PointFloor` replaces `ScalarShift` and `SmallBoxes` (#2545), `TwoMultiplet` replaces `HalfMultiplet` (#2718, #2732, #2746),
`ChiralAlignment.Input` replaces `TwoMultiplet` (#2758), `FrameRotations.Staged` replaces `ShortDistanceFrame` (#2771),
and `LatticeCharacter.ChargeTwo` replaces `LatticeCharge` (#2780).
`ChargeTwo` is a theorem from the index modulo four and the condition `turn` on the renormalization.
`CouplingRate` and the data `Energy.Formulas` are gone, and `PartitionSize` replaces `PartitionBound` (#2558). `Narrow` replaces `CouplingShift` (#2591). `Visible`, `LateFloor` and `WeightedSign` replace
`TwistBound`, `PointFloor` and `EnergyNonneg` (#2620). `Comparison` and `AtScaleSign`, with the same weights, replace `Visible` and `WeightedSign` (#2651), and `NativePair` replaces `RunningWitness` (#2673). `Pair` replaces
`NativePair` (#2691).
`conditions.txt` lists the conditions of the older averaged roots. Those of the present roots are the same without the four fields of `Formulas`, and with `NativeStages.StageData.turn`.
`Weaker.lean` and `Scalar.lean` compare their statements with the same older roots. They change only the estimates
(`WeakEstimates`) or the scalar (`AveragedRenorm`), respectively. The conditions are listed for the averaged scalar.
"""
import argparse, concurrent.futures as futures, importlib.util, os, re, shutil, sys, tempfile
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
DAG, GAP = HERE.parent / "lattice_gap_dag_20261229", HERE.parent / "lattice_gap_statement_20261229"
PROOFS = [HERE.parent / f"{x}_20261230" for x in (
    "schwartz_kernel", "reconstruction_leaves", "lattice_moves", "point_forms", "sector_root", "limit_form_bounded", "sector_vacuum", "sector_charges",
    "flux_real_time", "torus_ward_sum", "shell_transfer", "chessboard", "ward_real_time")]
PHYSICAL = HERE.parent / "mass_gap_u19_physical_sector_20261230"  # upstream's: the weaker forms of three leaves
SECTOR = HERE.parent / "mass_gap_u18_normalized_sector_20261230"  # upstream's: the count of free polynomials. Only the files below FreeRank: others have the names of files in PHYSICAL
COUNT = """CentralPolynomial ColourAction ColourMean ColourVolume FiniteSeparation FreeDimensions FreeRank GaugeSolutions GradedRead InvariantLift JetCoefficient JetPolynomial
    JetRows JetSymbols LeadingJet LinearRead MaxwellWave NameJets PolarBases PolarImage Polarization RadialWave ScaleJets SectorKernel SuperInterpolation SuperValues SymbolNull
    WavePower WavePrimitive WaveProjection WeylWave WordBlocks WordLift""".split()
LIFT = HERE.parent / "mass_gap_d01_residual_plus_transfer_20261230"  # upstream's: used by the count
ORDERED = HERE.parent / "mass_gap_d01_ordered_mass_comparison_20261230"  # upstream's: strictly positive masses
SELECTION = HERE.parent / "overlap_energy_selection_20261231"  # upstream's: the choice of the couplings and periods without EnergyGrowth
SQUARE = HERE.parent / "overlap_charge_square_20261231"  # upstream's: the charge square from the other leaves
WORDS = HERE.parent / "overlap_fixed_words_20261231"  # upstream's: the bounds for one fixed word at a time, without FilledCellsO
TESTS = HERE.parent / "overlap_periodic_tests_20261231"  # upstream's: the bound on the small torus for one fixed word of tests
MAGNETIC = HERE.parent / "overlap_magnetic_vacuum_20261231"  # upstream's: a signal in place of the pair bound
PERIOD = HERE.parent / "overlap_first_period_20261231"  # upstream's: one lower bound for each retained period
SLOPES = HERE.parent / "overlap_real_slopes_20261231"  # upstream's: only the real slopes of the bare coupling, without CouplingRate and Formulas
TRIAL = HERE.parent / "overlap_trial_shift_20261231"  # upstream's: the shift of the coupling only on the upper strip. TRIAL.tsv names the modules of the fitted trajectory that its examples use
SHARE = HERE.parent / "overlap_vacuum_share_20261231"  # upstream's: a mean share of the twisted vacuum in place of the bound at every coupling
PRESSURE = HERE.parent / "overlap_pressure_ratio_20261231"  # upstream's: the comparison of the two vacua only up to a factor exp(o(volume))
RUNNING = HERE.parent / "overlap_sparse_running_20261231"  # upstream's: the running of the coupling from one ordered pair of tests on a grid of scales
CHARGED = HERE.parent / "overlap_charged_wave_20261231"  # upstream's: the same test for two combinations of the charged fields that may be chosen
SCALAR = HERE.parent / "overlap_mass_scalar_20270101"  # upstream's: the laws of the scalar and the vector from four local equations
TRACE = HERE.parent / "overlap_trace_spin_20270101"  # upstream's: the equation for the trace from the other three
SYMMETRIES = HERE.parent / "overlap_lattice_symmetries_20261231"  # upstream's: used by AXIAL for the names of the charged fields
AXIAL = HERE.parent / "overlap_axial_current_20270101"  # upstream's: the equation for the axial current from the other two
CHIRAL = HERE.parent / "overlap_chiral_alignment_20270101"  # upstream's: a test of the flux in place of the equation for the scalar
ROTATIONS = HERE.parent / "overlap_frame_rotations_20270101"  # upstream's: the frame at short distance in two stages, first the rotations, then the charge
CHARACTER = HERE.parent / "overlap_lattice_character_20270101"  # upstream's: one given quarter turn is the charge, from ordered lattice words at mass 0
ORDER = HERE.parent / "overlap_ordered_index_20270101"  # upstream's: an index divisible by four makes the ordered words vanish exactly
INDEX = {  # the index theorem: divisible by four on every link field in the support of the cutoff
    "IndexTransport": HERE.parent / "overlap_index_transport_20270101",
    "WilsonCompare": HERE.parent / "overlap_wilson_comparison_20270101",
    "SplitIndex": HERE.parent / "overlap_split_index_20270101",
    "AffineLinks": HERE.parent / "overlap_affine_links_20270101",
    "IndexFour": HERE.parent / "overlap_index_four_copies_20270101",
    "LatticeLinks": HERE.parent / "overlap_lattice_links_20270101",
}
NULLTWIST = HERE.parent / "overlap_null_twist_20270101"  # upstream's: the condition `turn` asks for the values in the exterior algebra only
FLAT = {  # upstream's packages with their modules beside the README: ordered bases of words, used by the ordered index
    "PairedWords": HERE.parent / "mass_gap_u05_paired_words_20261230",
    "TwistedVacuum": HERE.parent / "mass_gap_u05_twisted_vacuum_20261230",
}
INDEXROOT = HERE.parent / "lattice_gap_index_root_20270101"  # the index theorem in place of `ChargeTwo`
STAGES = {name: HERE.parent / f"overlap_{where}_20270101" for name, where in {  # the present roots, `NativeStages`, and what they import
    "WeightTurn": "weight_turn", "ColumnTwist": "column_twist", "ReadingFit": "reading_fit", "LevelFlow": "level_flow", "VisibleFlow": "visible_flow",
    "NativeFlow": "native_flow", "NativeBound": "native_bound", "NativeDelay": "native_delay", "NativeWindow": "native_window", "NativeStages": "native_stages"}.items()}
FORMULAS = {"LatticeDag.Energy.Formulas." + x for x in ("W_hol", "W_eq", "F_def", "FP_def")}  # the conditions that the present roots do not ask for
TURN = "NativeStages.StageData.turn"  # the condition that only the present roots ask for; it has to be proved for the fields of the notes
THEOREMS = "final_of_open final_of_massless final_of_open_averaged final_of_massless_averaged AveragedRenorm.renorm final_of_open_weak final_of_massless_weak weak_iff final_of_open_selected final_of_massless_selected selected_of_five SelectedEstimates.share SelectedEstimates.pressure shift_iff_bounds equations_of_frame strictFinal_of_massless renorm_exact renorm_atMassZero act_of_frame facts_of_words chargesAct Massless.massComparison Massless.contact massless_atMassZero closed family small".split()
LEFT = "NativeStages.final_of_open_stages NativeStages.final_of_massless_stages NativeStages.final_of_open_averaged_stages NativeStages.final_of_massless_averaged_stages".split()
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PLAIN = {f"overlap_{x}_20261230" for x in ("stress_translation", "current_conservation", "spinor_trace_recovery", "translation_core",
                                           "odd_locality", "vacuum_recovery", "spectrum_condition")}  # their modules have no prefix


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def sources(gap):
    """Module name -> file, as in the verify.py of the two packages below."""
    files = {"XuGap." + p.stem: p for p in gap.U01.glob("*.lean")}
    for listing in (GAP / "Map/modules.txt", DAG / "modules.txt", *(p / "modules.txt" for p in PROOFS if (p / "modules.txt").exists())):
        for x in listing.read_text().split():
            top = "" if Path(x).parent.name in PLAIN else "CommonRing." if "/CommonRing/" in "/" + x else "XuGap."
            files[top + Path(x).stem] = HERE.parent / x
    files.update(("XuGap." + p.stem, p) for p in (DAG / "Shims").glob("*.lean"))
    files.update(("PhysicalSector." + p.stem, p) for p in PHYSICAL.glob("*.lean"))
    files.update(("PhysicalSector." + x, SECTOR / f"{x}.lean") for x in COUNT)
    files.update(("MassLift." + p.stem, p) for p in LIFT.glob("*.lean"))
    files.update((f"{top}.{p.stem}", p) for top, d in (("OrderedMass", ORDERED), ("PositiveMass", ORDERED / "positive")) for p in d.glob("*.lean"))
    files.update(("SlopeSelection." + p.stem, p) for p in (SELECTION / "SlopeSelection").glob("*.lean"))
    files.update(("ChargeSquare." + p.stem, p) for p in (SQUARE / "ChargeSquare").glob("*.lean"))
    files.update(("FixedWords." + p.stem, p) for p in (WORDS / "FixedWords").glob("*.lean"))
    files.update(("PeriodicTests." + p.stem, p) for p in (TESTS / "PeriodicTests").glob("*.lean"))
    files.update(("MagneticVacuum." + p.stem, p) for p in (MAGNETIC / "MagneticVacuum").glob("*.lean"))
    files.update(("FirstPeriod." + p.stem, p) for p in (PERIOD / "FirstPeriod").glob("*.lean"))
    files.update(("RealSlopes." + p.stem, p) for p in (SLOPES / "RealSlopes").glob("*.lean"))
    files.update(("TrialShift." + p.stem, p) for p in (TRIAL / "TrialShift").glob("*.lean"))
    files.update(("VacuumShare." + p.stem, p) for p in (SHARE / "VacuumShare").glob("*.lean"))
    files.update(("PressureRatio." + p.stem, p) for p in (PRESSURE / "PressureRatio").glob("*.lean"))
    files.update(("SparseRunning." + p.stem, p) for p in (RUNNING / "SparseRunning").glob("*.lean"))
    files.update(("ChargedWave." + p.stem, p) for p in (CHARGED / "ChargedWave").glob("*.lean"))
    files.update(("MassScalar." + p.stem, p) for p in (SCALAR / "MassScalar").glob("*.lean"))
    files.update(("TraceSpin." + p.stem, p) for p in (TRACE / "TraceSpin").glob("*.lean"))
    files.update(("LatticeSymm." + p.stem, p) for p in (SYMMETRIES / "LatticeSymm").glob("*.lean"))
    files.update(("AxialCurrent." + p.stem, p) for p in (AXIAL / "AxialCurrent").glob("*.lean"))
    files.update(("ChiralAlignment." + p.stem, p) for p in (CHIRAL / "ChiralAlignment").glob("*.lean"))
    files.update(("FrameRotations." + p.stem, p) for p in (ROTATIONS / "FrameRotations").glob("*.lean"))
    files.update(("LatticeCharacter." + p.stem, p) for p in (CHARACTER / "LatticeCharacter").glob("*.lean"))
    files.update(("OrderedIndex." + p.stem, p) for p in (ORDER / "OrderedIndex").glob("*.lean"))
    for name, where in FLAT.items():
        files.update((name + "." + p.stem, p) for p in where.glob("*.lean"))
    for name, where in INDEX.items():
        files.update((name + "." + p.stem, p) for p in (where / name).glob("*.lean"))
    files.update(("NullTwist." + p.stem, p) for p in (NULLTWIST / "NullTwist").glob("*.lean"))
    files.update(("IndexRoot." + p.stem, p) for p in (INDEXROOT / "IndexRoot").glob("*.lean"))
    for name, where in STAGES.items():
        files.update((name + "." + p.stem, p) for p in (where / name).glob("*.lean"))
    for module, *_, path in (x.split("\t") for x in (TRIAL / "TRIAL.tsv").read_text().splitlines()):
        files.setdefault(module, HERE.parents[2] / path)
    for root in (GAP, DAG, *PROOFS, HERE):
        for p in root.rglob("*.lean"):
            files.setdefault(".".join(p.relative_to(root).with_suffix("").parts), p)
    for module, source, _, path in (x.split("\t") for x in (ORDER / "FINITE.tsv").read_text().splitlines()):  # what OrderedIndex needs
        if files.setdefault(module, HERE.parents[2] / path) == HERE.parents[2] / path:  # an earlier registration of another file stays
            gap.got.ensure(sha256((HERE.parents[2] / path).read_bytes()).hexdigest() == source, f"{path} differs from FINITE.tsv")
    return files


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("--objects", type=Path, required=True)
    a.add_argument("--jobs", type=int, default=4)
    a.add_argument("--lean", default="lean")
    a.add_argument("--library", action="append", type=Path, default=[])
    a = a.parse_args()
    gap = load("statement", GAP / "verify.py")
    got, given = gap.got, a.objects.resolve()
    lean, libs, files = got.compiler(a.lean), got.libraries(a.library), sources(gap)
    got.ensure((given / "GapOfTheory.olean").exists(), "no GapOfTheory.olean in --objects")
    ours = [".".join(p.relative_to(HERE).with_suffix("").parts) for p in sorted((HERE / "LatticeOpen").rglob("*.lean"))]
    leaves = [x.split()[:2] for x in (HERE / "open.txt").read_text().splitlines() if x.strip()]
    conditions = [x.split("#")[0].split() for x in (HERE / "conditions.txt").read_text().splitlines() if x.strip()]
    got.ensure({x[0] for x in conditions} == {"prove", "scalar", "definition", "choice"}, "unknown kind in conditions.txt")
    tops = {"LatticeGap", "LatticeDag", "LatticeOpen", "PhysicalSector", "MassLift", "OrderedMass", "PositiveMass", "SlopeSelection", "ChargeSquare", "FixedWords", "PeriodicTests", "MagneticVacuum", "FirstPeriod", "RealSlopes", "TrialShift", "VacuumShare", "PressureRatio", "SparseRunning", "ChargedWave", "MassScalar", "TraceSpin", "LatticeSymm", "AxialCurrent", "ChiralAlignment", "FrameRotations", "LatticeCharacter", "OrderedIndex", "NullTwist", "IndexRoot", "FittedCoupling", *INDEX, *STAGES, *FLAT} | {q.name for p in PROOFS for q in p.iterdir() if q.is_dir()}
    deps, todo = {}, list(ours)
    while todo:
        m = todo.pop()
        if m not in deps:
            imports = re.findall(r"^import (\S+)", files[m].read_text(), re.M)
            deps[m] = [x for x in imports if x in files]
            for x in imports:
                got.ensure(x in files or x.split(".")[0] == "Mathlib" or (given / Path(*x.split("."))).with_suffix(".olean").exists(),
                           f"{m}: no source or object for {x}")
            todo += deps[m]
    for m in ours:
        text = re.sub(r"/-.*?-/|--[^\n]*", " ", files[m].read_text(), flags=re.S)
        got.ensure(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|set_option)\b", text), f"forbidden word in {m}")
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp)
        for top in given.iterdir():  # one root for each top-level name, as Lean requires
            if top.is_dir() and top.name in ("XuGap", "CommonRing"):
                (stage / top.name).mkdir()
                for x in top.iterdir():
                    if f"{top.name}.{x.stem}" not in deps:
                        (stage / top.name / x.name).symlink_to(x)
            elif (top.is_dir() or top.suffix == ".olean") and top.name not in tops:
                (stage / top.name).symlink_to(top)
        env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
        env.update(LEAN_PATH=os.pathsep.join(map(str, [stage, *libs])), LEAN_NUM_THREADS="1")

        def build(m):
            src = Path(*m.split(".")).with_suffix(".lean")
            (stage / src).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(files[m], stage / src)
            code, out = got.run([lean, "-j1", "--trust=0", "-o", src.with_suffix(".olean"), src], stage, env)
            got.ensure(code == 0 and "declaration uses 'sorry'" not in out, f"{m}\n{out[-3000:]}")

        graph, tasks = TopologicalSorter(deps), {}
        graph.prepare()
        with futures.ThreadPoolExecutor(a.jobs) as pool:
            while graph.is_active():
                tasks |= {pool.submit(build, m): m for m in graph.get_ready()}
                for t in futures.wait(tasks, return_when=futures.FIRST_COMPLETED)[0]:
                    t.result()
                    print("compiled", tasks[t], flush=True)
                    graph.done(tasks.pop(t))
        (stage / "Check.lean").write_text("import LatticeOpen.Count\nimport LatticeOpen.Weaker\nimport LatticeOpen.Selected\nimport LatticeOpen.Strict\nimport LatticeOpen.Choices\nimport LatticeOpen.Scalar\nimport LatticeOpen.Conditions\nimport LatticeOpen.ConditionsLeft\n#open_leaves\n#open_leaves_left\n#conditions\n#conditions_left\n" + "".join(f"#print axioms LatticeOpen.{t}\n" for t in THEOREMS) + "".join(f"#print axioms {t}\n" for t in LEFT))
        code, out = got.run([lean, "-j1", "--trust=0", "Check.lean"], stage, env)
        got.ensure(code == 0, out)
        found = [x.split() for x in re.findall(r"\bleft ((?:family|programme) \S+)", out)]
        got.ensure(found == leaves, f"the open leaves in Lean are not those of open.txt: {found}")
        zero = re.findall(r"\bleft massless (\S+)", out)
        want = [x for g, x in leaves if g == "programme" and x not in ("massComparison", "contact")] + ["contactZero"]
        got.ensure(zero == want, f"the open leaves at gluino mass 0: {zero}")
        inside, listed = set(re.findall(r"(?<!left )\bcondition (\S+)", out)), {x for _, x in conditions}
        got.ensure(inside == listed, f"the conditions inside the data types differ from conditions.txt: {inside ^ listed}")
        left = set(re.findall(r"\bleft condition (\S+)", out))
        got.ensure(FORMULAS <= inside and left == (inside - FORMULAS) | {TURN}, f"the conditions of the present roots are not those of conditions.txt without Formulas and with {TURN}: {left ^ (inside - FORMULAS | {TURN})}")
        conditions = [x for x in conditions if x[1] in left] + [["prove", TURN]]
        lists = re.findall(r"depends on axioms: \[([^\]]*)\]", out)
        got.ensure(len(lists) + out.count("does not depend on any axioms") == len(THEOREMS + LEFT), out)
        used = {x.strip() for y in lists for x in y.split(",")}
        got.ensure(used <= AXIOMS, f"axioms {used - AXIOMS}")
    print(f"PASS {len(deps)} modules compiled, {len(ours)} of them here; LatticeGap.Final follows from {len(leaves)} open leaves "
          f"({sum(x == 'family' for x, _ in leaves)} about the family of couplings, {sum(x == 'programme' for x, _ in leaves)} about one programme); at gluino mass 0 from {sum(x == 'family' for x, _ in leaves) + len(zero)}; "
          f"{sum(x == 'prove' for x, _ in conditions)} of {len(conditions)} conditions inside the data types have to be proved for the data, {sum(x == 'scalar' for x, _ in conditions)} more is the bound on the scalar; axioms {', '.join(sorted(used))}.")


if __name__ == "__main__":
    main()
