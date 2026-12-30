# Replaying the operator bound

## Revisions and scope

The replay code extends [the build and audit from
#1957](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4a2f75e998af1818dc1276888340c5335659de5f/n1/research/mass_gap_d01_residual_plus_transfer_20261230/replay.md) with a smaller input set, a
literal check of the new theorem type and a second
choice of graph. [inputs.py](inputs.py) reads committed
Git blobs. A shallow or single-branch checkout can be
missing some of these histories. The corresponding
GitHub pull refs are `refs/pull/1529/head`,
`refs/pull/1862/head`, `refs/pull/1957/head` and,
for the optional alternate run, `refs/pull/1952/head`.
Fetch the needed refs from the original repository
and check the commits with `git cat-file -t`.

| Inputs | Pin |
| --- | --- |
| 2,107 [GoT project modules](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3eff9b49f71c7342e4506a3a77fe5f5326bd45fb/n1/research/gap_of_theory_20261227), including the historical native source lock | `3eff9b49f71c7342e4506a3a77fe5f5326bd45fb` |
| 98 additional modules for the [lattice statement](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_statement_20261229/LatticeGap/Nodes.lean) and [draft graph](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Chessboard.lean) from [#1862](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1862) | `99e6d7ae646e67eaa47b7527776f901be300a7b6` |
| 17 additional modules for [subtractions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4a2f75e998af1818dc1276888340c5335659de5f/n1/research/mass_gap_d01_residual_plus_transfer_20261230/Mixed.lean) and [test functions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4a2f75e998af1818dc1276888340c5335659de5f/n1/research/mass_gap_d01_residual_plus_transfer_20261230/Tiles.lean) | `4a2f75e998af1818dc1276888340c5335659de5f` |
| Optional replacement of the 98 graph inputs from [#1952](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1952) | `f2a6505bd4ee47169aef65065b71b7b65e9405b0` |

[inputs.tsv](inputs.tsv) lists the 98 and 17 paths.
Each historical record pins the revision, path,
blob ID and SHA-256. The graph must be acyclic and
exactly reachable from [Operator](Operator.lean).
See the [GoT history note](../gap_of_theory_20261227/ROOT_PINNED_HISTORICAL_SCOPE.md)
for the scope of that input.

In the alternate graph four of the 98 files have
different bytes. The changes to `Bounds`, `FieldNodes`
and `Chessboard` are documentation. In
[`Scalar`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f2a6505bd4ee47169aef65065b71b7b65e9405b0/n1/research/lattice_gap_dag_20261229/LatticeDag/Scalar.lean)
the quantified bound on a single mark is stronger.
It allows an arbitrary center subject to a margin.
The derivative order is chosen before the radius.
[`BALL`](inputs.py) specializes the new condition at
zero with margin one, for periods of side greater than
$2(\rho+1)$. It replaces one expression in the proof of
[`MassLift.bounded`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4a2f75e998af1818dc1276888340c5335659de5f/n1/research/mass_gap_d01_residual_plus_transfer_20261230/Change.lean#L61).
The original blob and the resulting source are recorded
separately. The alternate run keeps every `StripBound`
source byte identical to the primary run.

## Commands

Use Python 3.10 or later, Lean 4.19.0 (`6caaee842e94`)
and the built libraries from the
[adjacent XuGap lock](../mass_gap_formal_20261227/lake-manifest.json),
including `Mathlib.olean`. Run from this directory with
new output paths. The kernel step is one large process.
Run the two replays sequentially on a 16 GB machine.

```sh
python3 -I -B -W error check_exact.py
python3 -I -B -W error verify.py --sources-only
python3 -I -B -W error -u verify.py --jobs 2 --out /tmp/strip-bound
python3 -I -B -W error audit_build.py /tmp/strip-bound

python3 -I -B -W error verify.py --freeze --sources-only
python3 -I -B -W error -u verify.py --freeze --jobs 2 --out /tmp/strip-frozen
python3 -I -B -W error audit_build.py --freeze /tmp/strip-frozen
```

[verify.py](verify.py) builds with `lean -j1 --trust=0`.
Local files additionally use `-DwarningAsError=true`.
They declare 314 theorems, 84 definitions, 17 structures
and one abbreviation. Each has a query in its defining
file and a second query in a fresh joint client of
`StripBound.Operator`. Reports may use only `propext`,
`Classical.choice` and `Quot.sound`. [audit_build.py](audit_build.py)
independently checks the expected manifest, staged source
files and object presence, reachability, inventory,
individual logs and the joint log. The retained objects
can be replayed with `verify.py --replay-only /tmp/strip-bound`
or `verify.py --freeze --replay-only /tmp/strip-frozen`.

The verifier builds `GoT.Defs` and `GoT.Stmt.Root` in
a separate directory and checks their object bytes.
It makes three checked substitutions in the pinned
[GoT replay driver](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3eff9b49f71c7342e4506a3a77fe5f5326bd45fb/n1/research/gap_of_theory_20261227/Replay.lean).
It switches the entry module, adds the 416 named
local roots with origin checks and requires
`StripBound.verified : StripBound.Claim`. In particular
it constructs the **literal** dependent type of
`StripBound.chessboard` from `Programme`, `Euclid` and
`Chessboard` and checks equality and theorem kind.
The original checks on `GoT.gapOfTheory : GoT.Stmt.Root`
remain. The driver replays the dependency closure into
an empty Lean kernel environment. It rejects unapproved
axioms, partial and unsafe constants and native evaluation
in that closure. This is a second use of Lean's kernel.
It establishes neither the hypotheses of the graph
nor their physical interpretation.

## Staged execution

The recorded runs used source-matched input objects
from [the staged mass-transfer build](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4a2f75e998af1818dc1276888340c5335659de5f/n1/research/mass_gap_d01_residual_plus_transfer_20261230/replay.md).
For the second run the verifier reused only the 2,203
unchanged upstream objects with no changed dependency
and recompiled all 19 remaining inputs. Each run
compiled all 65 local files and the joint client anew.

```sh
python3 -I -B -W error -u verify.py --jobs 2 \
  --input-objects /workspace/scratch/mz-full \
  --out /workspace/scratch/ch-full
python3 -I -B -W error audit_build.py /workspace/scratch/ch-full
python3 -I -B -W error -u verify.py --freeze --jobs 2 \
  --build-inputs-only --previous-inputs /workspace/scratch/mz-full \
  --out /workspace/scratch/ch-frozen-inputs
python3 -I -B -W error -u verify.py --freeze --jobs 1 \
  --input-objects /workspace/scratch/ch-frozen-inputs \
  --out /workspace/scratch/ch-frozen
python3 -I -B -W error audit_build.py --freeze /workspace/scratch/ch-frozen
```

Matching source files beside supplied objects do not
prove that those objects were built from the files.
The kernel check still runs. Use the full commands
above for a build without project object reuse.

| SHA-256 of | Digest |
| --- | --- |
| Primary inputs | `e5254f0476358ec47a77ce97159036a4a76b1db5c7ea053e5786488be800590c` |
| Alternate inputs | `a78be2435dd2479f613d19e22e629b7e0b8a3817e58e835bef456ed4de4c73d9` |
| Primary manifest | `0877d69a6a28fc26a747772a9d94b1ea028670809bd5c340482093a8529cd1ae` |
| Alternate manifest | `ef1a39af126d27aea8e1856517878c40dc49f29cb8d807f5c3324cb82ecd72d9` |
| 416 reports | `a39ad52897d2daa2864bbd7a7bf9f1eb07441ae978a79bacead568085da1ea7f` |
| Generated replay driver | `c086c60e0052a38fd06c2c850f1e1cbd82e46aefcb12aa68883b2705b413d242` |

Both runs passed. In each case the kernel accepted
74,221 constants over 2,287 project modules and
10,231 modules in all. Both printed
`GoT.gapOfTheory : GoT.Stmt.Root` with the three
standard axioms and `StripBound.verified : StripBound.Claim`
with 416 checked local roots. After the primary run
a [separate comparison](comparison.md) also checked
the independent theorem from #1980.

## Independent finite examples

[check_exact.py](check_exact.py) passed 73,022 exact
checks in 43 groups. They exercise finite matrices,
cyclic rotations and reflection inequalities, the
seam parity of even words, deletion with order
retained, the two scalar changes, face margins and
widths, delayed insertions, state superpositions,
volume prices and summable cutoffs. Adverse examples
cover a reversal without adjoint, pricing a tag with
only one orientation, nonalternating products, an
incorrect seam sign, a common cube that leaves a
state-dependent rate and a floor that gives negative
delay. These examples illustrate the estimates. The
proof for arbitrary periods and powers is in Lean.
