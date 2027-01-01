# Reproduce the boundary and vacuum results

Run from the directory containing this page with full Git history
and the locked libraries built in [the official project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3/n1/research/mass_gap_formal_20261227).
I used Git, elan, Lean 4.19.0 (`6caaee842e94`), Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b` and Python 3.12.14.
The [numerical checks](checks.md) also require NumPy and SciPy.
They are independent of proof checking.

## Immutable inputs

[inputs.py](inputs.py) reads four sets of Git objects.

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
  `--input-objects DIR` reuses all 2,897 upstream modules.
  Both options compile all 200 local modules, check the bytes of
  the corresponding input sources and require a complete input
  closure. Use trusted input builds. A source match alone cannot
  authenticate an existing object.
* `--build-inputs-only` stops at the 2,897 inputs.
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

I ran the source check and [all five controls](checks.md).
I compiled the 200 local files individually with one Lean
thread, `--trust=0` and `-DwarningAsError=true`. I assembled
a first tree from those objects and my previous verified heat
comparison build, checking the source bytes and import graph. The
[builder](verify.py) compiled `PublicCheck.lean`, which imports
only the joint result and asks about all 757 declarations.
The new reports matched the individual reports. The first kernel
pass completed on 30 December 2026 at 23:28:02 UTC.

For the second run I used
`verify.py --out DIR --jobs 2 --input-objects INPUTS` in a fresh
directory. It reused the 2,897 upstream modules, compiled all
200 local files again, checked the joint import and finished the
second kernel pass at 23:51:54 UTC. I ran `audit_build.py FIRST
--compare DIR` and `negative.py FIRST`. Both trees gave the counts
below, with all 3,097 project sources and compiled objects matching
byte for byte. The comparison includes the joint object.

The kernel check separately compiles `GoT.Defs` and `GoT.Stmt.Root`
and compares the objects. The extension of the historical replay
checks each local root's module, name and kind, the conjunction
in `Claim`, the four component proofs and the application in
`reflection_of_chiral`. It checks the trajectory and notes,
covariance, conventions, `BoundaryReduction` and the conclusion
`ReflectionPositiveO (exactNotes D)`. For the label action it
only checks that the premise is universally quantified. The
[specific label equation](Reduction.lean) is in the pinned source
and the kernel checks the proof with that equation.
The kernel rechecks reachable proof dependencies, including
`GoT.gapOfTheory`. Lean and the built libraries remain trusted.
The scientific interpretation needs separate review.

| Check | Observed |
|---|---|
| Project sources and project imports | 3,097 and 5,340 |
| Local modules and declarations | 200 and 757 |
| Kinds | 593 theorems, 159 definitions, 4 structures and 1 abbreviation |
| Both sets of axiom reports | 751 with all three standard axioms, 3 with `propext` only, 1 with `propext` and `Quot.sound`, 2 empty |
| Kernel | 11,041 modules overall and 78,672 constants, accepted `GoT.gapOfTheory` and all local roots |
| Sensitivity | 60 rejected audit mutations and one detected object mismatch |

SHA-256 digests for comparing builds follow.

| Item | Digest |
|---|---|
| Upstream manifest | `de18bebba314e80bf2b341021b063ba48a968b9b73dd746c69e31ecc3a56464e` |
| `manifest.json` | `e2fc0ab16c992b4d50dd45cfa256673e3557dbbdecfb4f5e3620575f3c85dea9` |
| `roots.txt` | `d8a5023d8308aa2ce3a1f748658515ad4dacda565645aceacfd9ace9831e458e` |
| `Replay.lean` | `de3e86e8066827f975ef954e37d93733abe835a2d3fb764de5fcabd5bf446c3f` |
| `readings.json` | `56eccd663f0a00b08992dc0e664869a296460c222b09728eeb89a92960817f06` |
| All project objects and joint object | `ba008bf4aee614ece31e062bfb5e99be87d1967f826c266fe0723dd8b7ac7698` |
| Comparison of project files and objects | `16ba967c69997ce24e9a2dadb8934af7da38bf60fff7e2dd35687ad88ff2cef5` |
