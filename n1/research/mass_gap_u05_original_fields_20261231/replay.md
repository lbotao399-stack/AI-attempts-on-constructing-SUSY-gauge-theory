# Reproduce the original field laws

Run from the directory containing this page with full Git history
and the locked libraries built in [the official project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3/n1/research/mass_gap_formal_20261227).
I used Git, elan, Lean 4.19.0 (`6caaee842e94`), Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b` and Python 3.12.14.
The [numerical checks](checks.md) also require NumPy.
They are independent of proof checking.

## Immutable inputs

[inputs.py](inputs.py) reads the following sets of Git objects.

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

* The [translation and time-form proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7a036a5481beaa2db2dd07c7e01931efbf548f18/n1/research/mass_gap_u05_time_forms_20261231/README.md)
  contributes 60 files at tree
  `d12a178d66ca474d71ad8514ad8ad22c77859fc5`.
* [StripBound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4087a3d745e00a844a75d6b0f1442a2eb4d9ad09/n1/research/mass_gap_u05_anisotropic_chessboard_20261230/README.md) and [MassLift](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4087a3d745e00a844a75d6b0f1442a2eb4d9ad09/n1/research/mass_gap_d01_residual_plus_transfer_20261230/README.md)
  contribute 65 and 41 additional files, respectively.
  Six further DAG and lattice-move modules come from the
  [same revision used for the basic lattice statements](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/054078e2c41532315882e23cc7970c1adfa3d2df).
  The five additional entry points are `StripBound.Operator`,
  `MassLift.Recenter`, `LatticeMove.Seam`,
  `LatticeDag.Ordered.Root` and `LatticeDag.Energy.Flux`.

**One explicit compatibility step.** In the staged copy of
[MassLift.Change](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4087a3d745e00a844a75d6b0f1442a2eb4d9ad09/n1/research/mass_gap_d01_residual_plus_transfer_20261230/Change.lean#L63-L69), the older proof
of a bound on one fixed ball uses a different form of the scalar
estimate. [inputs.py](inputs.py) checks the original Git object
and replaces this one proof expression with the specialization
at center zero and margin one from the chessboard build.
The period side eventually exceeds twice the radius plus twice
the margin. This admits the ball. The other arguments then
match. The replacement is a Lean proof with the same local
conclusion. No upstream file is written. The supplemental
manifest pins both original object IDs and the SHA-256 digests
of the actual sources used, including that proof.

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
  `--input-objects DIR` reuses all 3,546 upstream modules.
  Both options compile all 22 local modules, check the bytes of
  the corresponding input sources and require a complete input
  closure. Use trusted input builds. A source match alone cannot
  authenticate an existing object.
* `--build-inputs-only` stops at the 3,546 inputs.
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

On 31 December 2026 UTC the first pass used individual local
compiles with one Lean thread, `--trust=0` and
`-DwarningAsError=true`. It verified the source bytes against
the manifest, assembled the reference objects with the time-form
build and 112 further inputs, and checked all local axiom
reports again under a single import in `PublicCheck.lean`.
The first kernel run finished at 04:38:40 UTC.

The 112 additional files were also compiled from source in a
second tree. Their compiled bytes agreed with the reference
objects before the second local build. I used
`verify.py --out DIR --jobs 2 --input-objects INPUTS` with the
3,546 inputs in that tree, recompiled all 22 local modules,
repeated the joint checks and replayed the kernel through
04:44:01 UTC. I then ran `audit_build.py FIRST --compare DIR`
and `negative.py FIRST`. All 3,568 sources and objects and the
joint object matched byte for byte.

Both passes recompile `GoT.Defs` and `GoT.Stmt.Root` separately
and compare those objects. [verify.py](verify.py) checks the
four-part conjunction, types of the components and origin of
the requested roots. It independently checks the binders and
conclusion for `original_facts`, including the two conditional
energy premises and the separate derivative clause. It checks
the arity and conclusion of `reflections`. The historical theorem
and the local statements are both checked by the kernel. This
does not give the upstream estimates without their assumptions.

| Check | Observed |
|---|---|
| Sources and imports | 3,568 and 5,988 |
| Local declarations | 65 theorems, 20 definitions, one structure |
| Axiom reports | All 86 list only `propext`, `Classical.choice` and `Quot.sound` |
| Kernel | 11,512 modules including dependencies, 77,290 constants replayed |
| Audit controls | 91 mutations and one changed compiled object rejected |

One audit development run stopped on an unchanged test fixture
before counting mutations. I fixed the fixture to target the
actual kernel count and reran the audit. No Lean proof changed.

The digests are SHA-256 on the recorded toolchain.

| Item | Digest |
|---|---|
| 112 supplemental inputs | `9984206c3d7f27477734558b71a522b73521bba1061e95118a29ef779f3b6f49` |
| Complete upstream manifest | `3ed070d365edabe5a2869bab178adce6cfedbaf2b1c7336edb5d2e83f47c5bb4` |
| `manifest.json` | `06fee511037fd26ac614c557dc837230fcacae38527bd5ebe5f98749afe1e5fa` |
| `roots.txt` | `88d0f9b02f0a1978f517e7319a5d646937991ea95e436a22ea8e31fc1cd0a425` |
| `Replay.lean` | `c8c802b54abf37aaa1754c6da2ce02e2d419c319622bef4211ab272be77b9834` |
| `readings.json` | `d4580d40e34a8b8535fed17af5003cd2f46f0e2de9ec4cdebe190679fabb04c7` |
| Project objects and joint object | `03513dfaa787f9e7c64bb3ec1c02e84592980f3b84569986efc95584b597049e` |
| Comparison of project files and objects | `82712eab6ad702073a4cabd246a1435abeb1260fe73208c889aa0f30346e8c71` |
