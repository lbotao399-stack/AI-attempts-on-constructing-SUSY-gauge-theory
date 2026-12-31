# Reproduce the massive reflection results

Run from the directory containing this page with full Git history
and the locked libraries built in [the official project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3/n1/research/mass_gap_formal_20261227).
I used Git, elan, Lean 4.19.0 (`6caaee842e94`), Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b` and Python 3.12.14.
The [numerical checks](checks.md) also require NumPy.
They are independent of proof checking.

## Immutable inputs

[inputs.py](inputs.py) reads seven sets of Git objects.

* The [historical GoT theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3eff9b49f71c7342e4506a3a77fe5f5326bd45fb/n1/research/gap_of_theory_20261227)
  has 2,107 reachable project sources. Its original inventory
  and replay program are pinned by digest.
* A further 408 modules come from [the twisted vacuum revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/054078e2c41532315882e23cc7970c1adfa3d2df).
  They include the lattice definitions, ordered target and Wilson
  operations. The [path list](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3/n1/research/mass_gap_u05_paired_words_20261230/inputs.tsv)
  belongs to the next set of inputs.
* The [paired words revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3/n1/research/mass_gap_u05_paired_words_20261230/README.md)
  supplies 222 additional files, including the comparison matrix
  and positive form.
* The [heat comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/71a41639990b9144dbbb217b5c75eb1747f2412e/n1/research/mass_gap_u05_heat_identity_20261230/README.md)
  contributes 160 sources. The loader pins its directory by tree,
  reconstructs the file paths and verifies the combined manifest
  before using any local declarations.
* The [boundary and chiral comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43d77c8743a1804e301d71508d446c9e277b797c/n1/research/mass_gap_u05_boundary_words_20261230/README.md) supplies
  200 additional sources, pinned by tree
  `a6395d090b0d0984f7f6d9e94d80758098b960ae`. The
  [heat directory](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/71a41639990b9144dbbb217b5c75eb1747f2412e/n1/research/mass_gap_u05_heat_identity_20261230/README.md) above has tree
  `39b8562e7aaa14ac21052aa72b9b11e294335342`.
* The [zero-free disk and sparse tests](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/307b7e31a01fbea4962fdf8c4efca77d28a284b4/n1/research/mass_gap_u05_vacuum_disk_20261230/README.md) supply
  127 sources, pinned by tree
  `e8d73b1da0aa9fa9d47e86cecc6d08b7158619db`.
* The [extensive-order and finite stencil results](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/016090ead75a00c3fbc410e7eb974e70e36915c7/n1/research/mass_gap_u05_extensive_orders_20261231/README.md)
  supply 66 sources, pinned by tree
  `2886449102056230cd950adcd0401be041eb553e`.

The builder checks that every source is reachable, checks the
import graph and records inherited Git objects and file digests.
The proof uses the definitions at these revisions. It makes no
implicit compatibility claim for a later version of the DAG.

## Commands

A complete build into a new directory can take hours.

```sh
set -e
python3 -I -B -W error -u verify.py --sources-only
stage=$(mktemp -d)
python3 -I -B -W error -u verify.py --out "$stage/all" --jobs 2
python3 -I -B -W error -u audit_build.py "$stage/all"
python3 -I -B -W error -u negative.py "$stage/all"
```

* `--got-objects DIR` reuses only the 2,107 historical modules.
  `--input-objects DIR` reuses all 3,290 upstream modules.
  Both options compile all 84 local modules, check the bytes of
  the corresponding input sources and require a complete input
  closure. Use trusted input builds. A source match alone cannot
  authenticate an existing object.
* `--build-inputs-only` stops at the 3,290 inputs.
  `python3 -I -B -W error -u verify.py --replay-only "$stage/all"`
  repeats the kernel run, rewriting the driver, roster and log.
* [audit_build.py](audit_build.py) recounts declarations, checks
  both report sets and validates the reference build digests.
  Add `--compare DIR` to audit a second tree and compare every
  project source and compiled object plus the joint object.
  [negative.py](negative.py) tests the audit in a private copy
  without modifying any retained input.
* The binary digest identifies the output on this toolchain.
  A differing platform or compiler build needs investigation
  before using the comparison as evidence of reproducibility.
  A retained log alone cannot demonstrate proof checking.

## Verification record

I ran the builder's source check and [all five controls](checks.md).
For the first run I compiled the 84 files separately with one
Lean thread, `--trust=0` and `-DwarningAsError=true`. I checked
the source bytes and assembled those objects with the 3,290
inputs from my previous extensive-order build. The
[builder](verify.py) compiled `PublicCheck.lean` with only
`MassBridge.Result` imported. All 294 axiom reports agreed with
the individual reports. The first kernel pass completed at
03:07:14 UTC on 31 December 2026.

For the second run I used `verify.py --out DIR --jobs 2
--input-objects INPUTS` in a fresh directory. It reused the
3,290 inputs, recompiled all 84 local sources and rechecked the
joint import. The second kernel pass finished at 03:27:49 UTC.
I ran `audit_build.py FIRST --compare DIR` and `negative.py FIRST`.
The comparison includes all 3,374 project sources, compiled
objects and the joint object. They matched byte for byte.

The replay compiles `GoT.Defs` and `GoT.Stmt.Root` separately
and compares the objects. It checks every local root's name,
module and kind, the conjunction in [Claim](Result.lean), the types
of the four component proofs and four interface types.
The additional checks cover `Native.selection`, `FaceInputs.time`,
`ActualInputs.bounds` and `FaceInputs.period_transfer` including
their comparison hypotheses and target constants. Lean, the
compiled libraries and trusted input builds remain dependencies.
Scientific interpretation needs separate review.

| Check | Observed |
|---|---|
| Project sources and imports | 3,374 and 5,746 |
| Local modules and declarations | 84 and 294 |
| Kinds | 209 theorems, 78 definitions, 5 structures and 2 abbreviations |
| Each set of 294 axiom reports | 293 list `propext`, `Classical.choice` and `Quot.sound`. The remaining declaration `CoverCode` uses `propext` and `Quot.sound` |
| Kernel | 11,318 modules overall and 79,427 constants, accepted `GoT.gapOfTheory` and all local roots |
| Sensitivity | 133 rejected audit mutations and one detected object mismatch |

The following SHA-256 digests identify the builds.

| Item | Digest |
|---|---|
| Upstream manifest | `f8eaa851a9e6b11ae5f1134199a254d1f9ac1ed75703ba92312dfcfa7ab67df8` |
| `manifest.json` | `313fef14f367865f0845680aa696e0dcf25d4122dceabf5d6ee3b8e6430d9455` |
| `roots.txt` | `ece549aebf34f684d5a2ed012193dad6b2b243f4869b49b35afb57add5abdfad` |
| `Replay.lean` | `5b58b634a508f5c4823d9f5bc959b78128e7e044c86559dedb595b4cf218456e` |
| `readings.json` | `0bd48208a7672972d2b5f32ab883aa089cf9cb16c31f2f38e00a4ca7d3ab3300` |
| All project objects and joint object | `8f2d5a20ed35dcb67b5cb41deed33faa309c3c017dbdd63d1fe14b01c26d70f7` |
| Comparison of project files and objects | `5aa59e94cee29f2c62e32ffe28585fd6b8b5eed937fc88a4f01d9ea8d7f36c11` |
