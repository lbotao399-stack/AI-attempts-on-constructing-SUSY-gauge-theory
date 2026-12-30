# Immutable inputs and reproduction

The new branch `local-1655-actual-higher-saturation-budget` has a single parent at the main input below. The ZIP receipt records the local commit, base, trees, hashes and incremental Git bundle. The receipt lives outside the commit it identifies. All relative project references in this lane use the declared main. No changes to earlier packets, shared paths, ownership, grades or public services are part of this supplier.

| Input | Commit | Tree |
|---|---|---|
| [Main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d) | `2132234d97c878a75827fbc268fe8642d228f42d` | `967f700802ecee881992ac170871f40dbf43e6eb` |
| [Frozen port](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f16318c1a7f9c442db24e901d70bd5e6a54a14a5/formal) | `f16318c1a7f9c442db24e901d70bd5e6a54a14a5` | `e8df6fc3b0e18f4d3445a6c61b0649a72366b286` |
| [November donor](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0) | `986dd35e0c0c930b90b0cd5886fb066ff7126be0` | `91795db484ac3175bc4de69403ee9ddd356db381` |
| [PF client Base64](https://chatgpt.com/api/library/files/libfile_fde3_f-16374ea1fd34819190d3acae3b570cbe_ac4d8ffdf50881918bae4c0128691740/download) | `e3e62d0e2ee696eaca6c353433b8f178c23ff52a` | `f5989d6302e7c8907ecfb4755ef3afe4f1668192` |
| [Moving contacts Base64](https://chatgpt.com/api/library/files/libfile_fde3_f-54ac939de4108191ad070d04ce4052cb_ac4d8ffdf50881918bae4c0128691740/download) | `db304286e4aee88ccf2dcbe86e4de706653d35c0` | `1bdc6014e6443c686cb7e1a25f63cb226f0ab7fa` |
| [Support transport Base64](https://chatgpt.com/api/library/files/libfile_fde3_f-c4c47cd35ef08191823ae4e851a23366_ac4d8ffdf50881918bae4c0128691740/download) | `cf6cf904524f4c7c78e0d26bf306c64240abc48e` | `4b3d7a17fd5ce55edce35cd0fb8b154d993f412f` |
| [Contact integral Base64](https://chatgpt.com/api/library/files/libfile_fde3_f-546196e01ba081918e17d479dbc1d5ba_ac4d8ffdf50881918bae4c0128691740/download) | `7ffe0f82ca6d2f6b31e2874357b1a18f927b5274` | `953a44a624e435ca0fd88f32d986eb11a158c845` |
| [Spectral mass Base64](https://chatgpt.com/api/library/files/libfile_fde3_f-2f6e8bff88188191a35753c7560711b3_ac4d8ffdf50881918bae4c0128691740/download) | `863ebcae41a0d6cfca0b2ce6a9da2fa39205e1bf` | `cf5f9f3c9258391259804355c492962335cecb8a` |
| [Weighted moments Base64](https://chatgpt.com/api/library/files/libfile_fde3_f-6139ddeef67081919e4e20fe10740a4c_ac4d8ffdf50881918bae4c0128691740/download) | `7ee01532cbae1dd07158ccf0e82a0d19b193ae15` | `fc95c7850005aae22a719efc0716e10046629134` |

The PF packet contains the pfaffian supplier at `b052ad2d600422a39d28ff89a068b74c13c8c0de`. [pins.json](pins.json) records each input ZIP digest and lane tree, main file digests, and the common dependency graph. The spectral packet and the integration packet share the exact support and PF suppliers. The reference-only table in the JSON includes the low-rank pressure, low-list and first-quartet papers plus prior comparison pins inherited from the weighted moments packet. None of these reference-only files is an import.

## Local preparation

The disposable assembly from the earlier lane is reused. Its source-only Git tree excludes `.lake` and contains 16,547 files, `c7e69ac4ebaedb01cbee8e89bdcf4886e12ee671`. Recreate it outside the main working tree with the following commands, with `REPO` pointing to a clone having the frozen port. Set the official Linux Lean 4.32.0 distribution first on PATH and keep the Lean 4.19.0 binary separately.

```sh
git init -q donor
git -C donor fetch --depth 1 --no-tags https://github.com/yang-mills-group/OpenAI-chiral-20261115.git 986dd35e0c0c930b90b0cd5886fb066ff7126be0
git -C donor checkout --detach FETCH_HEAD
git -C "$REPO" archive f16318c1a7f9c442db24e901d70bd5e6a54a14a5 formal | tar -xf -
python3 -I formal/port.py assemble donor project
cd project
```

Use the PF packet's `RUN.md` shallow Git checkout recipe for the nine pinned packages, preserving the manifest. Its SHA-256 is `357c14078b3355546494d9a1b9a48fc3759fd2ccc15d0adb9ca59a1ac7a83826`. The local disposable build reused the prior algebra objects and built the missing measure, functional calculus and YM dependencies from source. The official Mathlib cache was unavailable here. No new dependency revisions were selected. These combined targets suffice to reproduce the staged builds.

```sh
LEAN_NUM_THREADS=4 lake build Mathlib.Data.Matrix.Mul Mathlib.Data.Fintype.Powerset \
 Mathlib.LinearAlgebra.Matrix.Defs Mathlib.Algebra.Module.LinearMap.Defs \
 Mathlib.Data.Nat.Factorial.Basic Mathlib.Data.Nat.Choose.Basic Mathlib.Data.Finset.Basic \
 Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Complex.Basic Mathlib.Tactic.Ring \
 Mathlib.LinearAlgebra.Matrix.Notation Mathlib.Tactic.FinCases \
 Mathlib.Algebra.Polynomial.Roots Mathlib.Algebra.Polynomial.Eval.Coeff
LEAN_NUM_THREADS=4 lake build Mathlib.MeasureTheory.Integral.Bochner.Basic
LEAN_NUM_THREADS=4 lake build Mathlib.MeasureTheory.Measure.Haar.Basic Mathlib.MeasureTheory.Integral.Bochner.Set
LEAN_NUM_THREADS=3 lake build YM.CF.Fock.Laplace YM.CF.Lattice.Slow YM.CF.Lattice.Overlap YM.CF.Lattice.Anti YM.CF.Matter.Mass
LEAN_NUM_THREADS=3 lake build Mathlib.Analysis.Matrix.Order Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
LEAN_NUM_THREADS=3 lake build YM.CF.Fock.PfMinor
```

## Replay

[replay.py](replay.py) expects the assembled project, the six exact packets in the table order as ZIP files or Base64, then the Lean 4.19 executable. It runs in a new temporary output directory with a controlled Lean path. It verifies the commit receipts, prior dependency pins, main files, original donor and port hashes when provided, the version and tracked package revisions. Local `#print axioms` checks are appended to temporary copies for theorems missing a source audit. Requests for the old `PFSlice` and `YMHook.lean.in` are unnecessary. Neither is imported here.

The exact command in this environment, after placing the assembled Lean 4.32 toolchain on the path with `source /tmp/ftboot/pfresume/env`, was

```sh
python3 -I -B -u replay.py /tmp/ftboot/project /tmp/contact/pf.b64.txt /tmp/contact/readback.b64.txt /tmp/int/s.b64.txt /tmp/int/readback.b64.txt /tmp/mom/sib18.txt /tmp/mom/readback.b64.txt /tmp/ftboot/lean-4.19.0-linux/bin/lean --donor /tmp/ftboot/donor --port /tmp/ftboot
```

The arguments are the assembled project, PF, moving contacts, support, integrated contacts, spectral mass, weighted moments and the 4.19 executable. ZIP files can replace their ASCII encodings. If replaying from the packet alone add `--base /path/to/pinned/main`. The run uses no network and creates fresh module objects. The donor and port paths turn on hash checks for their pinned files. The new code requires Lean 4.32 and imports the actual YM graph. Only the archived moving-row algebra is also tested in 4.19. No 4.19 compatibility claim is made for the new 4.32 modules.

## What was checked

The live coordination snapshot during this work was
`310869a1e206cedf3061f85ce24d2b80e4e568eb`. The earlier
`research_start_main` entry is retained as history from the M packet.
The main input and sole parent remain `2132234d97c878a75827fbc268fe8642d228f42d`.
Coordination, priority, conventions, catalog and index are read-only.
The packet serves the original #907 F physical observation on the
November Wilson, overlap, Fock and Pfaffian substrate. It leaves
the maintainer's port, registration and all external decisions intact.

The [full record](replay.txt) is the successful stdout with the command
above. Python 3.12.14, SymPy 1.14.0 and Lean 4.32.0 were used.
It verifies 46 main files, 13 base checks in the PF loader,
42 donor and 42 assembled hashes, two port hashes, the pinned
manifest packages and six packet receipts. The assembled YM and
mathlib objects from the earlier build are reused. All 74 supplier
modules in this replay are recompiled in a new directory, with
`-j1 -DwarningAsError=true`. There are 722 theorem/lemma declarations
matched, 49 local. The 729 axiom reports include additional named
declarations in the prior packets. Only `propext`, `Classical.choice`
and `Quot.sound` occur. The 4.19 run separately checks five archived
theorems. The build rejects placeholders, new axioms and native
decision shortcuts in the supplier modules. This is an elaboration
and dependency audit of the listed suppliers. There is no claim of
rebuilding every library object or every module of the donor.

All new declarations use `Higher1655`. The new Lean imports run from
M's `MomentEvent` to the following files.

| File | Verified interface |
|---|---|
| [HigherSpectral](HigherSpectral.lean) | `next_exact` gives the coefficient at the actual zero count plus two. `integrated_next` uses a trace lower bound only on the corresponding leading stratum. `trace_step` gives $(\operatorname{Tr}(I-G)-2k)c_k\le 2(k+2)c_{k+2}$ at **every** degree. `integrated_trace` takes a trace lower bound on the support. |
| [HigherHeat](HigherHeat.lean) | `heat_modes`, `heat_group` and `heat_cont` give the actual matrix powers, multiplicities and continuity on corrected support. The Lean index $k$ means power $k+1$. |
| [HigherFilter](HigherFilter.lean) | `residual_lead` proves the spectral subtraction on the leading stratum. `residual_nonneg` and `residual_decreasing` cover arbitrary supported fields for $h\le1$. |
| [HigherLaw](HigherLaw.lean) | `J_identity`, `J_nn` and `J_mono` integrate this subtraction. `low_pair` treats an actual selected upper-arc mode with $(L+1)\lvert z\rvert^2\le1/2$. `filtered_bound` proves the integral inequality for a nonnegative integrable function with the displayed pointwise square bound. |

Here the side is supplied as $N=2n$, with `n` in Lean unrelated to
the physical tile. The fieldwise spectral inputs are the checked
`resolves` diagonalization, gap and pairing on the adjoint plaquette
cap. The gauge input uses `SymmetricFaces` and
`Gauge1655.HaarLaw a β b sym e [] [] (fun _ => 1) Z` with $a>0$,
available by `Gauge1655.originalIntegral` in the pinned integration
packet. Its `Z` is a *polynomial* for this law. Its coefficient norms
are the $z_j$ by `Moment1655.spectral_vacuum`. In the analytic notes
the bare $Z$ means the untwisted massless value. Neither the Wilson
lower constants in [UV](UV.md), the identification of a sorted
deletion with the hypothesis of `filtered_bound`, nor asymptotic
or index assumptions are part of the new Lean claims.

## Additional checks and review

Run the following commands in this directory. For the last command
pass the path to the pinned main checkout as the only argument when
working outside it. [precedents.json](precedents.json) pins the three
additional original comparisons in UV. [review.txt](review.txt)
contains the output of the last command.

```sh
python3 -I -B uv_checks.py
python3 -I -B budget_checks.py
python3 -I -B review_checks.py
```

The first two also ran inside the full replay. Diagnostics cover
cyclic traces at even $N$, the free AP spectrum, 924 product lists,
420 additional heat lists, 2,500 strict decreases, 3,125 translated
arrays, symbolic chiral blocks, 15,625 endpoint arrays, 160 unrestricted
parity cases and exact checks at dyadic ties. The small root example
in `budget_checks.py` uses four quartets and exponent two. The
separate integer-power test checks the scale formula for both parities.
The orientation and parity counterexamples are algebraic tests.
Only the support-wide paper proofs apply to the physical laws.

OpenAI Codex authored the packet with same-family AI subagents.
The principal calculation covers `HigherHeat`, `HigherFilter`,
`HigherLaw`, Budget, integration, checks and packaging. The spectral
subagent wrote `HigherSpectral` and independently reviewed the two
supplementary proofs and Budget. The UV subagent wrote the hard-band
derivation and diagnostics, then independently checked Budget §§1–2,
the three later Lean interfaces and integer examples. The opening
subagent wrote the adaptive one-link comparison and independently
reviewed Budget §3 against the original occupied words and M.
These are AI scope reviews only, with no scientific acceptance or
grade implied.

Two failed steps affect interpretation. A residual error bounded
only by $e^{-c/a}$ in a localized vector estimate would multiply
an unknown low budget. Budget (8) uses a weighted commutator
without that error. The first draft also confused M's atom sum
with F's grouped variation. Review identified the distinction.
The corrected §3.1 gives the height-$c$ calculation exhibiting
the failure before grouping. Opening now specifies the grid cutoff
and the constant for general exponents. The initial symbolic
four-slot test with real skew off-diagonal entries and identical
charge blocks failed the skew check. The recorded test uses
imaginary symmetric entries compatible with these charge blocks
and verifies skewness and the overlap identity explicitly.
