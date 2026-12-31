# Reproduce the heat comparison

Run from the directory containing this page with full Git history
and the locked libraries built in [the official project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3/n1/research/mass_gap_formal_20261227).
I used Git, elan, Lean 4.19.0 (`6caaee842e94`), Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b` and Python 3.12.14.
The [numerical checks](checks.md) also require NumPy and SciPy.
They are independent of proof checking.

## Immutable inputs

[inputs.py](inputs.py) reads three sets of Git objects.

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
  `--input-objects DIR` reuses all 2,737 upstream modules.
  Both options compile all 160 local modules, check the bytes of
  the corresponding input sources and require a complete input
  closure. Use trusted input builds. A source match alone cannot
  authenticate an existing object.
* `--build-inputs-only` stops at the 2,737 inputs.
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

I ran the source check and [all four controls](checks.md).
I compiled the 160 local files individually with one Lean
thread, `--trust=0` and `-DwarningAsError=true`. I assembled
a first tree from those objects and my previous verified paired
words build, checking the source bytes and import graph. The
[builder](verify.py) compiled `PublicCheck.lean`, which imports
only the joint result and asks about all 680 declarations.
The new reports matched the individual reports. The first kernel
pass completed on 30 December 2026 at 21:10:20 UTC.

For the second run I used
`verify.py --out DIR --jobs 2 --input-objects INPUTS` in a fresh
directory. It reused the 2,737 upstream modules, compiled all
160 local files again, checked the joint import and finished the
second kernel pass at 21:29:01 UTC. I ran `audit_build.py DIR
--compare FIRST` and `negative.py DIR`. Both trees gave the counts
below, with all 2,897 project sources and compiled objects matching
byte for byte. The comparison includes the joint object.

The kernel check separately compiles `GoT.Defs` and `GoT.Stmt.Root`
and compares the objects. The extension of the historical replay
checks each local root's module, name and kind, the conjunction
in `Claim`, the three component proofs and the exact premises and
conclusion of `reflection_of_direction`. The latter must use
`NumberData`, `Conventions` and `OneSided` for the same notes
and conclude `LatticeDag.Ordered.ReflectionPositiveO`.
The kernel rechecks reachable proof dependencies, including
`GoT.gapOfTheory`. Lean and the built libraries remain trusted.
The scientific interpretation needs separate review.

| Check | Observed |
|---|---|
| Project sources and project imports | 2,897 and 5,022 |
| Local modules and declarations | 160 and 680 |
| Kinds | 525 theorems, 153 definitions and 2 structures |
| Both sets of axiom reports | 673 with all three standard axioms, 5 with `propext` only, 1 with `propext` and `Quot.sound`, 1 empty |
| Kernel | 10,841 modules overall and 77,543 constants, accepted `GoT.gapOfTheory` and all local roots |
| Sensitivity | 46 rejected audit mutations and one detected object mismatch |

SHA-256 digests for comparing builds follow.

| Item | Digest |
|---|---|
| Upstream manifest | `b2d4f0682f14b3b740f3648eaf599b24c73b25bc8f4571de78c3f70f3191ef68` |
| `manifest.json` | `e7842e75eabe7224790139525cafbb5db2ec98848751a741119c44b53532aa74` |
| `roots.txt` | `27381e172634ef904170c6da985833c980afba50fe89104ea288c67b8462bc03` |
| `Replay.lean` | `c06a726e0880ce2811e0c92aa0d57f9e8a5f384881e83e3d83687cd216b3e3ad` |
| `readings.json` | `387bfdd51c7fa2fcd493a7c81d114f739a47835317765658bc5182d65fae0b38` |
| All project objects and joint object | `30de01f6065096ccd14924563ed55d67bc56a66a1edeacdb0ac8132534d1e289` |
| Comparison of project files and objects | `07c7c7fa7cf039c6150e1437142d24123dbf7eff16adcb6a2e40d27de18b7afc` |
