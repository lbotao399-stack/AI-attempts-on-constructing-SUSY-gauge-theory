# Lean replay for the joint Ward tests

## Reproduce

The first scientific input is `c6ef42e004d3ab0d632724a3c6b106969bd4adca`.
The two-column specialization also uses `4dfebd93dbebbd4869258ce18f46451c1dcfffc5`.
The latter contains all 102 original Lean inputs unchanged, together
with the five additional inputs from #2334. The coefficient comparison
uses one further file from #2670 at `3c4721e4797237b52edd1aa2023fb0da88a9753e`.
The other 107 source files are unchanged at this third pin.
From a checkout of the submitted head, with the dependencies in the
existing `mass_gap_formal_20261227` Lake package at their locked revisions,
run

```sh
cd n1/research/mass_gap_formal_20261227
lake exe cache get
python3 -X utf8 -I -B ../lattice_gap_ward_interpolation_20261230/verify.py --kernel
```

For a shorter run, `--target Core` checks the abstract argument and
`--target Weights` also checks the concrete weight-seven calculation.
`--target Bridge` includes the affine-line test on the original Ward
leaf. `--target Physical` includes the S and T current criterion.
`--target Canonical` adds the proof identifying the input rows of
`originalSTReading` with the smooth readings of the shifted currents.
The default `Relative` adds the common coefficient criterion with
relative tolerances and no choice of a preferred coefficient.
`--inputs-only` checks the source digests and constructs the bundles without
running Lean. Omit `--kernel` to stop after compilation and axiom checks.

## Scope of the run

The verifier checks the toolchain, Lake configuration, manifest and
dependency checkout revisions. It uses an empty project build directory,
the pinned Mathlib cache and the other locked Lake libraries.
[sources.json](sources.json) fixes the 108 upstream Lean source files
by SHA-256 after LF normalization. `Split/Charges/List.lean` and
`LatticeSymm/Action.lean` each occur in two units with disjoint
declarations. The names under `WardCheck` are
the **generated compilation units**. This is a focused source replay.
It does not build the entire mass-gap dependency graph or exercise the
standalone discovery of every upstream import.

For the original project sources, the verifier takes whole files or
explicit line ranges containing declarations with their proofs.
It groups them in sections, retains the needed Mathlib imports, replaces
project import edges by bundle edges and selects diagnostics centrally.
The new source files are taken whole apart from import lines. No replacement
for the physical declarations or their proofs is supplied. In particular
the nonzero denominator, integrability, exchange, ordering, parity and
reflection facts used by the bridge are checked from source. The imported
`MassLift.six` and the existing dictionary theorem `current_mem` are included.
The excerpt of #2670 contains just the three definitions `originalSVector`,
`originalTVector` and `originalSTReading`. It does not load or certify
the other clients or the chronological inverse from that packet.

The kernel pass uses the pinned
[Replay.lean](../gap_of_theory_20261227/Replay.lean) prefix and
[replay driver](../lattice_gap_scalar_centering_20261230/ReplayDriver.lean.in)
with the entry module and expected module root changed to this replay.
It reads objects as data and checks the transitive closure of the 139
new theorem roots from an empty kernel, including the declarations below
those roots in Mathlib and Lean. Helpers outside that closure are covered
only by the compilation and the listed axiom reports.

## Recorded run

On Windows with Python 3.12.14 and the toolchain printed below,
I used the package at the first pin, Mathlib at
`c44e0c8ee63ca166450922a373c7409c5d26b00b` and the other eight
dependencies at the revisions in the package manifest. The original
source bytes were matched to the Git blobs at the three pins before the
run. Here `PACKET` denotes this directory and `SOURCE_ROOT` the staged
root with those files in their original relative locations.

For the table below I used the verifier's `bundle` and `build`
functions in a dedicated directory, keeping successful groups between
corrected runs. Each saved group was checked against its final compiler
input and object hash, and against the digests of all direct dependency
receipts, recursively up to the target. I then ran its `kernel_replay`
on all 16 groups together. This is a serial build with a joint replay.

The following commands in the package exited 0.

```sh
lake env lean --version
lake exe cache get
python.exe -X utf8 -I -B "$PACKET/verify.py" --root "$SOURCE_ROOT" --inputs-only
```

The cache reported 6641 of 6641 files. An earlier attempt to regenerate
the first 15 groups in one empty directory was interrupted after SU2, during
Labels, with no final exit code. No result from that attempt is counted.
The first 15 groups also passed a separate joint kernel check with
126 roots, 44999 constants and 211 compiler reports.

Each module was compiled with
`lean -j1 --trust=0 -DElab.async=false -o WardCheck/NAME.olean WardCheck/NAME.lean`.
The kernel driver ran with `lean -j1 --run Check.lean STAGE CORE LIBRARY...`.
The columns give the exit status, number of axiom reports and SHA-256 of
the exact compiled UTF-8 source including its imports and diagnostics.

```text
Lean (version 4.19.0, x86_64-w64-windows-gnu, commit 6caaee842e94, Release)
WardCheck.Core         exit 0    67   b7a83e1b879dcf1314d38bc6e8d72061d2db06d3f72693c22e9506fc1787a1fd
WardCheck.SU2          exit 0     0   c7256fe97e9260db913254a682d38faa8be18c7ebd3d333de77b54f292dd92e0
WardCheck.Labels       exit 0     2   c419b28d97c1b05a33c82ad04c24eaf52e06b5cbc4741ca57ca54b4586a660f4
WardCheck.Weights      exit 0    41   8aae5278e6b6f831e946ca6e9ae80dd19134469afe34d971ef2f4f5f248091be
WardCheck.Vac1         exit 0     0   bf3ac7bcee4c71e09393666ebc70a9b6992dc8ea63257146e3340d2514f2196b
WardCheck.Vac2         exit 0     0   dfc3720f7e3c5605cc94baacf48e6c3ce1e55dcb1461eb3e333f3a55a5212a45
WardCheck.Vac3         exit 0     0   373b301a7aae7f070714188dfe48e93975a6700a92e27426f5149d430a3862c4
WardCheck.Vac4         exit 0     0   c98e2f629faad44034e5101b5ee80994c9ed9a1779e31b1ed9b7cdcc16f1954a
WardCheck.Vac5         exit 0     0   0ff4a3f5f48fbde223d9bd5acca3cd179bdcaf999186a7872639a83320a033c2
WardCheck.Space        exit 0     1   04666e664c48a72f575a906203fad93d537d2a93118b184823e312165a25a902
WardCheck.Reflection   exit 0     2   edc95385b7d061f352e4f1f820db752d87c48fc8ee36d910ff454a5d11157873
WardCheck.OrderedData  exit 0    10   92add264fc5fc3c6b15522165ca4bd7462ea16911a86087748a3d1c9e9efac76
WardCheck.Bridge       exit 0    55   ed97dc7d957e933c9a7af92f16bc83d8d4a719ebbcf0d2cba1732c957cd0bd95
WardCheck.Physical     exit 0    17   a906182b6319b2ca193515a9349cad843cc63fe6f86b23006389aa1e4ddc19b7
WardCheck.Canonical    exit 0    16   3e01b074ae83fab3387f5b66bf42ff75c594a8f0bea81b847683812292c6ebd8
WardCheck.Relative     exit 0    18   c220770d2f9696d8450668d9f310ed142d1fb77523a7b9cae200b53c2fab6ba3
empty kernel 139 theorems
kernel input 139 roots, 45033 constants
kernel accepted 139 roots, axioms #[propext, Classical.choice, Quot.sound]
kernel exit 0 16 modules
```

The stock compiler printed the tactic suggestion below in the original
`Vac3` sources. It did not issue a warning.

```text
Try this: abel_nf
```

**Development failures.** A full DAG compilation was not completed. An
exploratory attempt to reuse `OriginalFilteredCoordinates.lean` from
packet 115 failed under this pin at the independent-family API. That file
is not used. The proof in `Lift.lean` splits the specified observation
kernel directly. Early tests also found a strict-order lemma name and an
unresolved space in the bounded-array quotient. These were fixed by using
the pinned order lemma and explicit space arguments. For the classical
readout the first tests failed to infer a `Fin` numeral, and a stock run
exited 1 when rewriting `ι_leftInverse` through a dependent exterior
algebra. The revised proof supplies `Fin 1` and evaluates the left inverse
on the constant function at its unique coordinate. No failed run or
provisional axiom report from an error is counted below.

The first `Space` excerpt omitted `Trajectory.sub`, so the stock compiler
exited 1. Its full original definition, including the two subsequence
limits, is now included from `LatticeGap/Final.lean`, lines 131–146.

The first `Bridge` exited 1 at a reduction timeout in `flux_iff` and an
unknown `eq_neg_of_neg_eq` in the shell calculation. The revision names
the residual explicitly, gives that lemma a larger heartbeat budget and
uses congruence under negation. The extended core was recompiled after
the two-block argument was added. A redundant closing tactic reported by
the linter in the affine-line fit was removed.

The first `Physical` exited 1 because `flux` was ambiguous between
`MassLift.flux` and `LatticeDag.Ordered.flux`. The scalar calculation
now names the ordered lattice flux explicitly.

Before adding the canonical rows I also ran the first 14 groups together
in an empty directory. The kernel accepted the 115 theorem roots in
that run, with 44971 constants in the closure and the same three axioms.
The compiler returned 195 axiom reports. The first trial of the added
`Canonical` group exited 1 at two uses of `rw` on a conjunction inside
an `if` in `read_pair`. Simplification with `and_comm` handles the
dependent decidability argument. No diagnostic from that failed proof
was used in the table.

The first `Relative` trial exited 1. The multiplication lemma used there
was absent at this pin. A rewrite by commutativity matched the weight
index before the response sum and failed on the dependent label space.
The revised proof uses `lt_of_mul_lt_mul_left` and specifies each
response to be exchanged.

## Axiom reports

The lists below group all 229 successful `#print axioms` reports by
axiom set and namespace. Each name is relative to its displayed namespace.

**227 declarations with `Classical.choice`, `Quot.sound`, `propext`**

* `WardInterpolation` — `separating`, `mem_of_small_restrictions`, `Fits`, `exact_on`, `fits_iff`, `obstruction`, `sharp`, `extend_visible`, `filtered_section`, `common_lift`, `tail_neBot`, `closed_pullback`, `null`, `GermSpace`, `germ`, `germ_eq`, `boundedGerm`, `boundedGerm_zero`, `closed_null`, `clip`, `block_closure`, `Raw`, `Value`, `readArray`, `constants`, `constants_injective`, `scalar`, `scalar_constant`, `Observations`, `Current`, `observe`, `correct`, `Matches`, `read_of_matches`, `matches_of_read`, `TestOn`, `columns`, `blockTarget`, `closeAt`, `testOn_iff_norm`, `exact_test`, `test_of_exact`, `budget`, `budget_le`, `finite_iff`, `tail_obstruction`, `of_iterated`, `Limits`, `invisible`, `invisible_iff`, `same_class`, `unique_mod`, `descent_iff`, `on_classes`, `test_of_decay`, `reconstruct`, `finite_generators`, `coupled`, `freeze_pair`, `full_line`, `common_parameter`
* `WardInterpolation.Limits` — `error`, `residual`, `raw`, `finite_limit_iff`
* `MassLift` — `six`
* `LatticeGap.FilledWeightSevenHalves` — `current_mem`, `originalSVector`, `originalTVector`, `originalSTReading`
* `WardWeights` — `currentLabel`, `currentLabel_mem`, `Coeffs`, `assemble`, `assemble_apply`, `assemble_mem`, `hull`, `old_mem`, `new_mem`, `traced`, `project_two`, `class_equal`, `move_curvature`, `flip_curvature`, `mixed_mem`, `traced_mem`, `projected_mem`, `invariant_mem`, `assemble_onto`, `blade`, `blade_flip`, `probe`, `probe_free`, `read_curvature`, `read_plane`, `theta`, `read_spin`, `eval_current`, `eval_pair`, `read`, `read_old`, `read_new`, `read_assemble`, `assemble_injective`, `coordinates`, `current_count`, `thirty`, `at_most_31`, `SixTests`, `six_criterion`, `six_obstruction`, `even_singlet`, `even_six`, `odd_current`, `mix`, `split_assemble`, `mix_odd`, `mix_injective`, `oddOutputs`, `mix_mem`, `project_mem`, `odd_exact`, `twenty_four`, `at_most_25`
* `LatticeMap` — `vacuumNonzero`
* `LatticeDag.Symmetry` — `lpar_dim`, `lrefl_dim`
* `LatticeDag.Ordered` — `good_word`, `corrAO_nil`, `corrAO_single`, `fieldAO_add`, `fieldAO_smul`, `WardBesideHalf`
* `LatticeDag.Action` — `NameDims`
* `LatticeDag.Construct` — `MirrorList`
* `PairedWords` — `order_parity`
* `LatticeDag.OneMap` — `expect_obsPar`
* `WardInterpolation.Native` — `slot`, `Probe`, `reference`, `reference_ok`, `observations`, `shell`, `current`, `tiny_iff`, `flux_iff`, `install`, `Shift`, `shift_pair`, `install_mirror`, `install_dims`, `Checks`, `ward_iff`, `finite_ward_criterion`, `parity_value`, `order_par`, `twist`, `twist_tests`, `fieldAO_par`, `corrAO_par`, `flipped`, `insert_par`, `shell_par`, `anchor_zero`, `corrected_odd`, `Trials`, `project_fit`, `trials_iff`, `Reduced`, `reduced_iff`, `install_reduced`, `shell_affine`, `Currents`, `Question`, `response`, `design`, `response_affine`, `TwoBlocks`, `line_ward_iff`, `pair_in_window`, `act_in_window`, `current_in_window`, `current_recovered`, `sColumn`, `tColumn`, `column_formula`, `current_anchor_zero`, `shell_scale`, `scale_flux`, `Realizes`, `realizes_scale`, `two_columns_iff`, `pair_trace`, `pair_label`, `pair_reverse`, `read_pair`, `read_act_pair`, `plane_row`, `read_S`, `read_T`, `read_ST`, `fromReading`, `fromReading_eq`, `original_columns_iff`, `relax`, `divide_fit`, `allowed`, `mem_allowed`, `common_direction`, `attempt`, `directions`, `attempt_mono`, `attempt_direction`, `swap_direction`, `pair_direction`, `errorAt`, `Relative`, `response_scale`, `errorAt_iff`, `relative_pair`, `fixed_direction_iff`, `relative_iff`
* `LatticeSymm` — `pair_dim`, `current`, `current_dim`, `names`, `act_mul`

**1 declaration with `Quot.sound`, `propext`**

* `WardInterpolation` — `tailFilter`

**1 declaration with no axioms**

* `WardInterpolation` — `Site`
