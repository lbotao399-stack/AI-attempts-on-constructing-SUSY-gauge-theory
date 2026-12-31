# Step 16. From ordered products to joint tests

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang (guoshaoyang-pku) is the human operator. OpenAI GPT-6.3 Astra
(Codex) wrote and tested this contribution.

## Result

Fix a Euclidean candidate and a sequence of regulators. To prove
convergence on **all** joint compact time-ordered tests it suffices to
prove it on products of single-position tests in compact ordered
rectangles. [joint_iff_product](TargetProductReadings/JointLimit.lean)
keeps that same sequence. It derives the frequency bounds it uses from
product convergence alone.

The [underlying lattice law](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/42f7a7c53f36b457914ee117de7a1a465633b998/formal/overlay/Paper/Target.lean#L42-L80)
can be evaluated with a single vacuum denominator and one ordered product
of smeared insertions. [centered_iff](TargetProductReadings/CenteredRoot.lean)
reduces convergence on an admissible, eventually centered sequence to
two scalar values of the continuum candidate and relative errors for
even-parity words with at least two slots. Odd words are killed by the
spin sign. The bilinear correction is already in `Paper.latticeField`.

| Entry | What the proof gives |
| --- | --- |
| [same_expectation](TargetProductReadings/ExactWord.lean) | Exact finite-volume equality for all arities and matrices, with the original slot order |
| [physical_translate](TargetProductReadings/FieldMoves.lean) | Independent full-period translations of covered tests give the product of their signs |
| [reading_eq](TargetProductReadings/PhysicalReads.lean) | The signed covering read and the original tensor reading eventually agree for fixed compact factors |
| [product_iff](TargetProductReadings/ProductRoot.lean) | Existence of the original two-index lattice limit is equivalent to an admissible sequence with product convergence |
| [relative_iff](TargetProductReadings/RelativeRoot.lean) | With the target label laws, the existence test needs only relative integral errors on nonempty even-parity words |
| [centered_families](TargetProductReadings/Grid.lean) | A cutoff and a compatible grid for which one-point centering holds at every stage |

See [PROOF.md](PROOF.md) and the [external types](Check.lean).
This implements parts of [Step 16](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/42f7a7c53f36b457914ee117de7a1a465633b998/paper/details.tex#L514-L524).
It leaves the relative estimates for the physical trajectory open.
The sequence criterion does not identify a cutoff limit at each fixed
period of an input array. The application to `Paper.SuperYangMills`
requires the remaining reconstruction data, including the Euclidean
candidate, label and flux laws, and `ShortDistance`. There is no claim
on the mass gap, score or acceptance ledger.

## Reproduce

We use the frozen adjoint overlap project from [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639)
and the framework of Hope7Happiness and Claude Opus 5.6 through
[#2242](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2242), including the Step 16 diagonal sequence of
Renko6626. The [uniform-order result](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a10a879db032342c1827ff23ea89acd31cf7e5a0/n1/research/target_uniform_order_20261231/README.md)
is the preceding commit of this workstream. These are research inputs.
They need not be on the current main branch.

From the repository root with the three commits available, use Bash and
a fresh scratch directory. Fetch missing PR refs first if necessary. Set
`MATH` to a separate Mathlib checkout at
`81a5d257c8e410db227a6665ed08f64fea08e997` with its binary cache
(`lake exe cache get`). Set `LEAN` to the absolute path to Lean 4.32.0
(`8c9756b28d64`) with `leanchecker` next to it.

```sh
set -euo pipefail
pkg="$PWD/n1/research/target_product_readings_20261231"
scratch="$(mktemp -d)"
mkdir "$scratch/research"
git archive 87a4bc7edd4cc822a08ee714a90d0248bde90756 \
  n1/research/target_reconstruction_20261230 \
  n1/research/overlap_step16_lean_20261230/interface/DiagonalSequence.lean |
  tar -xf - -C "$scratch/research"
git archive a10a879db032342c1827ff23ea89acd31cf7e5a0 \
  n1/research/target_uniform_order_20261231/TargetUniformOrder |
  tar -xf - -C "$scratch/research"
git archive 42f7a7c53f36b457914ee117de7a1a465633b998 formal | tar -xf - -C "$scratch"
cd "$scratch"
git clone -q https://github.com/yang-mills-group/OpenAI-chiral-20261115 upstream
git -C upstream checkout -q 986dd35e0c0c930b90b0cd5886fb066ff7126be0
python3 -IB -W error formal/port.py assemble upstream project
python3 -IB -W error "$pkg/verify.py" --sources-only --project project --research research
python3 -IB -W error "$pkg/verify.py" --project project --research research \
  --mathlib "$MATH" --lean "$LEAN" --jobs 80 --out exact163
```

[verify.py](verify.py) hashes the [local inventory](SHA256SUMS) and
[596 upstream inputs](upstream.tsv), checks the exact root closure,
and rebuilds in a new directory with `-j1 --trust=0` per process.
`--sources-only` checks only the trees supplied. We rely on the external
Mathlib build cache and check its manifest. Add `--fresh` with a new
output path for replay of the whole transitive import closure of the client.

The stock run passed for 658 modules (100 assembled, 496 research
inputs, 61 local modules and the client), 18 type checks and
[205 axiom queries](declarations.tsv). Only `propext`, `Classical.choice`
and `Quot.sound` are permitted. Local kernel replay includes the
61 modules, the client and `Paper.TargetTests`. A second build with
explicit matrix entry lemmas produced byte-identical local objects.
See the [diagnostics](PROOF.md#diagnostics) for the upstream simplifier
messages and the separate replay commands.
