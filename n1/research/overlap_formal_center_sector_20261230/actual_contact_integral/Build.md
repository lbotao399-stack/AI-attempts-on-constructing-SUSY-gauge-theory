# Immutable inputs and reproduction

All source links in [README](README.md) and [the proof note](MeasureReview.md) use the declared main. The local branch `local-1655-actual-contact-integral` starts exactly there. The package's `RECEIPT.json` records the local commit, full tree, lane tree, base, hashes and incremental bundle. The receipt is external to the commit it identifies. No remote mutation, issue update, PR, scoring change or generated shared index is part of this supplier.

| Input | Commit | Tree |
|---|---|---|
| [Main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d) | `2132234d97c878a75827fbc268fe8642d228f42d` | `967f700802ecee881992ac170871f40dbf43e6eb` |
| [Frozen port](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f16318c1a7f9c442db24e901d70bd5e6a54a14a5/formal) | `f16318c1a7f9c442db24e901d70bd5e6a54a14a5` | `e8df6fc3b0e18f4d3445a6c61b0649a72366b286` |
| [November donor](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0) | `986dd35e0c0c930b90b0cd5886fb066ff7126be0` | `91795db484ac3175bc4de69403ee9ddd356db381` |
| [PF client Base64](https://chatgpt.com/api/library/files/libfile_fde3_f-16374ea1fd34819190d3acae3b570cbe_ac4d8ffdf50881918bae4c0128691740/download) | `e3e62d0e2ee696eaca6c353433b8f178c23ff52a` | `f5989d6302e7c8907ecfb4755ef3afe4f1668192` |
| [Moving contacts Base64](https://chatgpt.com/api/library/files/libfile_fde3_f-54ac939de4108191ad070d04ce4052cb_ac4d8ffdf50881918bae4c0128691740/download) | `db304286e4aee88ccf2dcbe86e4de706653d35c0` | `1bdc6014e6443c686cb7e1a25f63cb226f0ab7fa` |
| [Support transport Base64](https://chatgpt.com/api/library/files/libfile_fde3_f-c4c47cd35ef08191823ae4e851a23366_ac4d8ffdf50881918bae4c0128691740/download) | `cf6cf904524f4c7c78e0d26bf306c64240abc48e` | `4b3d7a17fd5ce55edce35cd0fb8b154d993f412f` |

The archived PF client contains the exact earlier `pfaffian` dependency, commit `b052ad2d600422a39d28ff89a068b74c13c8c0de`. [pins.json](pins.json) gives all archive digests, sibling lane trees, 24 main source hashes and nine manifest revisions. In particular both imported siblings reference exactly the same PF ZIP, Lean release, donor and Mathlib. I read the support text in contiguous Library windows and decoded exactly 1,813 lines. The research-start coordination snapshot was `fadafaef55451936377e916326e1da45f1ace3d7`. I retained the claimed task boundary and the earlier source basis.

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
```

## Replay

[replay.py](replay.py) expects the assembled project, the three exact packets in the table order as ZIP files or Base64, then the Lean 4.19 executable. It runs in a new temporary output directory with a controlled Lean path. It verifies the commit receipts, prior dependency pins, main files, original donor and port hashes when provided, the version and tracked package revisions. Local `#print axioms` checks are appended to temporary copies for theorems missing a source audit. Requests for the old `PFSlice` and `YMHook.lean.in` are unnecessary. Neither is imported here.

The command from this lane after `source /tmp/ftboot/env32` is

```sh
python3 -I -B -u replay.py /tmp/ftboot/project /tmp/contact/pf.b64.txt /tmp/contact/readback.b64.txt /tmp/int/s.b64.txt /tmp/ftboot/lean-4.19.0-linux/bin/lean --donor /tmp/ftboot/donor --port /tmp/ftboot
```

If working from the ZIP outside a main checkout, add `--base /path/to/pinned/main`. The default mode requires the direct YM path. `--level finite` is limited to the finite algebra and abstract integration law. `--level measure` also checks the Bochner realization and the integrated spectator lemma. The 4.19 run covers only the exact archived `Moving` module. This new supplier requires the assembled 4.32 dependency graph. [replay.txt](replay.txt) is the compiler and diagnostic transcript.

## Scope of review

OpenAI Codex supplied the finite algebra, ordered tensor, spectral-filter, Haar, tags, polar, six-plane, replay and packaging work. Same-family `/root/bootstrap` supplied the Bochner realization and built the missing upstream modules. `/root/flat` supplied the real-basis lift and exact gauge diagnostics. `/root/gf2` supplied [MeasureReview](MeasureReview.md), independently rebuilt the four initial algebra modules and audited 32 theorems. `/root/flat` independently reran the two-side sign enumeration with [reviewer.py](reviewer.py), checked 98,304 quaternion cases per side and checked the spin and charge conventions. These are scoped same-model checks. A distinct external research review remains for integration. The paper arguments for almost-everywhere rank, symmetries and strict variance remain separate from the compiler evidence.


## Checks against the live repository and original build

At 03:44 UTC on December 30 a read-only refresh returned main `d8e36655addeb1e8727385fb3095ba1ad7f9190b`. The #1655 coordination row remained in place. Of the 24 pinned main inputs only COORDINATION and the research index differed. Later `MovingObserver` is #305's growing observer on a separate track. I kept the stated main pin.

[Dependency build receipt](dependencies.txt) records the successful Bochner, Haar and original five-target stages (2,481, 2,515 and 3,066 jobs including reuse). They completed between 01:57 and 03:44 UTC on December 30. The original YM sources emitted 20 deprecation or linter warnings across 11 files. I rechecked the retained source-only index against the assembly excluding `.lake` after building and found no differences. No upstream sources or objects are redistributed.

Early checks caught a missing unfolding of the skew block and insufficiently explicit polynomial sum rewrites. The polar proof needed an explicit passage from the matrix order to positive semidefiniteness. Testing the shorter import list removed the dependence on the full CFC order file from that module. All three fixes preserve the source definitions.

## Independent client check

After the direct import passed, `/root/gf2` independently elaborated the arbitrary-spectator and six-law clients. Those two proofs are included as `originalSpectator` and `existSix` in [GaugeSum](GaugeSum.lean). The reviewer rebuilt the exact final GaugeHaar and GaugeSum sources against the already built dependencies, then checked all 100 public theorem names in the 13 final files. [The independent log](independent.txt) records the inputs, Lean test and output. The only private helper is `realMate`, which also occurs through `flatInv`. The second scoped review by `/root/flat` checked 33 specialist declarations before the two extra wrappers and confirmed the signed source and support conventions. The README now explicitly states the massless zero case and the total-mass factor in strict Cauchy–Schwarz.

The initial row proofs used a generic integration interface to avoid depending on a partial YM environment. The final direct instantiation imports the original support transport and Fock modules. I added `originalPieces` to expose ambient Bochner integrability even before applying cancellation. An initial clover continuity proof needed an explicit complex scalar and the first draft of the pre-cancellation statement needed its local integral bindings disambiguated. Those fixes precede the direct replay of the final modules.

## Replay result

The final fresh full replay exited zero. It rebuilt 56 Lean modules from pinned supplier files and local sources against the assembled original imports. Its 541 standard-axiom checks include all 101 new theorems, 100 public and one private, in 13 local Lean files. The dependency transcript is separate from this count. Each final Lean file was matched against the SHA-256 reported in the full replay. Both exact Python suites passed. The pre-existing Lean 4.19 moving module separately passed five checks.
