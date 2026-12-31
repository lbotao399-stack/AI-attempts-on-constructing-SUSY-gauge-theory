# Reproduce the translation and reflection results

Run from the directory containing this page with full Git history
and the locked libraries built in [the official project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3/n1/research/mass_gap_formal_20261227).
I used Git, elan, Lean 4.19.0 (`6caaee842e94`), Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b` and Python 3.12.14.
The [numerical checks](checks.md) also require NumPy.
They are independent of proof checking.

## Immutable inputs

[inputs.py](inputs.py) reads eight sets of Git objects.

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

* The [massive comparison and selection](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/73ba7284cbb80b0428348da9557c168db78d3c1d/n1/research/mass_gap_u05_massive_reflection_20261231/README.md) supply
  84 sources, pinned by tree
  `faec351a6d669aa8851f7d5b4559699ab68f4d40`.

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
  `--input-objects DIR` reuses all 3,374 upstream modules.
  Both options compile all 60 local modules, check the bytes of
  the corresponding input sources and require a complete input
  closure. Use trusted input builds. A source match alone cannot
  authenticate an existing object.
* `--build-inputs-only` stops at the 3,374 inputs.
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

The first pass compiled all 60 local modules separately, with
one Lean thread, `--trust=0` and `-DwarningAsError=true`. It
assembled those objects with the 3,374 verified inputs of the
massive comparison build, checking the source bytes. The
[builder](verify.py) compiled `PublicCheck.lean` with only
`TimeForms.Result` imported. All 207 axiom reports matched the
standalone reports. Kernel replay finished at 04:02:31 UTC on
31 December 2026.

The second pass used `verify.py --out DIR --jobs 2 --input-objects INPUTS`
in a fresh directory. It reused those 3,374 inputs, recompiled
every local file and repeated the joint check. The second
kernel replay finished at 04:16:54 UTC. I ran
`audit_build.py FIRST --compare DIR` and `negative.py FIRST`.
All 3,434 project sources and objects and the joint object
matched byte for byte.

Both replays recompile `GoT.Defs` and `GoT.Stmt.Root` separately
and compare the objects. The driver checks the origin and kind of
all the declared roots, the four-part statement in [Claim](Result.lean)
and the types of its component proofs. In addition, it compares the
full binder and conclusion expressions for `invariant`,
`translations` and `modulo_leaf`. This includes the point
functions, ordinary contact hypothesis and adjoint modulo null
labels precisely where required. The replay relies on Lean, the
library build and the trusted input build. Scientific interpretation
requires independent review.

| Check | Observed |
|---|---|
| Project sources and imports | 3,434 and 5,806 |
| Local modules and declarations | 60 and 207 |
| Kinds | 163 theorems and 44 definitions |
| Each set of 207 axiom reports | 206 use `propext`, `Classical.choice` and `Quot.sound`. The definition `ray` uses only `propext` |
| Kernel | 11,378 modules overall and 79,641 constants, accepted `GoT.gapOfTheory` and all local roots |
| Sensitivity | 115 rejected audit mutations plus a changed compiled object |

The following SHA-256 digests identify the build.

| Item | Digest |
|---|---|
| Upstream manifest | `98164cc3c78f02a4f2b860acf5b43fadc8a7115a41d270470373b3c39277dafe` |
| `manifest.json` | `072326bdd252a4fe0f8b8351648870b58393c89ac1d2da1106530ed95fd2f5f7` |
| `roots.txt` | `6f1025b1d5eed26a999753a131366860764525b309bc65201be95251bee440ea` |
| `Replay.lean` | `cd0f36dc6653a4745519ce00dafad14d46359ed5cda3305ff1416e17b796df76` |
| `readings.json` | `b72eea5db6ba74ce9a9d48f6cdfb94439516803a9bbc08d63186dcb31eb1e385` |
| All project objects and joint object | `e0d2c1f62cb0f52ec22e257b05065aac936807b6a815bdff19836db85070ce17` |
| Comparison of project files and objects | `ab2ffd38c7b68fecd0ce5a4748fe7f0d8b1ee4c1d477b5975ebaa2f02b6dccd3` |
