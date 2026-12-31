# Reproduce the mass and moment results

Run from the directory containing this page with full Git history
and the locked libraries built in [the official project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3/n1/research/mass_gap_formal_20261227).
I used Git, elan, Lean 4.19.0 (`6caaee842e94`), Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b` and Python 3.12.14.
The [numerical checks](checks.md) also require NumPy.
They are independent of proof checking.

## Immutable inputs

[inputs.py](inputs.py) reads five sets of Git objects.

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
  `--input-objects DIR` reuses all 3,097 upstream modules.
  Both options compile all 127 local modules, check the bytes of
  the corresponding input sources and require a complete input
  closure. Use trusted input builds. A source match alone cannot
  authenticate an existing object.
* `--build-inputs-only` stops at the 3,097 inputs.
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
For the first run I compiled the 127 files separately with one
Lean thread, `--trust=0` and `-DwarningAsError=true`. I checked
the source bytes and assembled those objects with the 3,097
inputs from my previous boundary comparison build. The
[builder](verify.py) compiled `PublicCheck.lean` with only
`SeaDisk.Result` imported. All 494 axiom reports agreed with
the individual reports. The first kernel pass completed at
01:02:03 UTC on 31 December 2026.

For the second run I used `verify.py --out DIR --jobs 2
--input-objects INPUTS` in a fresh directory. It reused the
3,097 inputs, recompiled all 127 local sources and rechecked the
joint import. The second kernel pass finished at 01:18:48 UTC.
I ran `audit_build.py FIRST --compare DIR` and `negative.py FIRST`.
The comparison includes all 3,224 project sources, compiled
objects and the joint object. They matched byte for byte.

The replay compiles `GoT.Defs` and `GoT.Stmt.Root` separately
and compares the objects. It checks every local root's name,
module and kind, the conjunction in [Claim](Result.lean), the types
of the four component proofs and the conditional conclusion in
`reflection_of_sparse`. It checks the trajectory, notes, covariance,
conventions, `SparseReduction` and `ReflectionPositiveO (exactNotes D)`.
For the label action the driver checks universal quantification.
The pinned source specifies the equation, and the kernel checks
the proof with that equation. Lean and the compiled libraries
remain trusted. Scientific interpretation requires separate review.

| Check | Observed |
|---|---|
| Project sources and imports | 3,224 and 5,556 |
| Local modules and declarations | 127 and 494 |
| Kinds | 400 theorems, 92 definitions, one abbreviation and one inductive type |
| Each set of 494 axiom reports | All list `propext`, `Classical.choice` and `Quot.sound` |
| Kernel | 11,168 modules overall and 79,581 constants, accepted `GoT.gapOfTheory` and all local roots |
| Sensitivity | 66 rejected audit mutations and one detected object mismatch |

The following SHA-256 digests identify the builds.

| Item | Digest |
|---|---|
| Upstream manifest | `09f33746fd81113d88fd4ee56ba7151cc17ae8d13404f1e63c762875db28eb45` |
| `manifest.json` | `c529c486e6d54519588242e7476cf3860117afc87d0c06e2e872bfebf1f6c6dc` |
| `roots.txt` | `6583a83cb7a36f47faf5e696589b01e50051fda0ae07da22fe68f242f50a907a` |
| `Replay.lean` | `9d882534aa686fc2a803a5305ac8d4289728dae14684db15c40e3b950e222312` |
| `readings.json` | `1008936474d9797cd2c6e91f27c604146245f0b695c6cd68b2ecfcc4fe6af67c` |
| All project objects and joint object | `6ab2035b05699dca367cafc603f86eadfea6f21658b3c70f44704ec4acb84349` |
| Comparison of project files and objects | `404519f3d703ee8e4793e029ad7e3cb8ed2fb5ae707d2ea7db9147128b2e1714` |
