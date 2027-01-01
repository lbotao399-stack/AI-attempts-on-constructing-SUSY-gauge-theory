# Step 16. From finite lattice readings to the joint-test limit

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang (guoshaoyang-pku) is the human operator. OpenAI GPT-6.3 Astra
(Codex) wrote and tested this contribution.


## Result

For a specified cutoff, map of labels and Euclidean candidate, when can
one realize the original [lattice limit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/87a4bc7edd4cc822a08ee714a90d0248bde90756/n1/research/target_reconstruction_20261230/TargetReconstruction/Statements/Root.lean#L55-L74)?
[finite_iff](TargetUniformOrder/FiniteRoot.lean) gives an exact criterion
using one regulator and finitely many tests at each accuracy.
The budgets are chosen **once for all accuracies**. Every test at a
given stage uses the same lattice spacing, period, coupling and field
matrix. This includes tests of different arities and label words.

The underlying lattice expectation, sum, field order, fermion parity
blocks and time factors are those of the target. The [external client](Check.lean)
checks the types against the upstream declarations.

| Entry | What the proof gives |
| --- | --- |
| [uniform_iff](TargetUniformOrder/Uniform.lean) | A uniform distribution bound from pointwise tail bounds and a common finite order with arbitrary constants at each period |
| [lattice_iff](TargetUniformOrder/Limit.lean) | The same lattice limit on the same path from the two successive limits and the common order |
| [window_limit](TargetUniformOrder/Window.lean) | Both limits from polynomial bounds and almost-everywhere convergence of oscillatory readings |
| [countable_iff](TargetUniformOrder/CountableRoot.lean) | An equivalent existence criterion on a fixed countable family, with a shared choice of subsequences proved in Lean |
| [finite_iff](TargetUniformOrder/FiniteRoot.lean) | An equivalent existence criterion by simultaneous finite stages for any chosen atlas |

See [PROOF.md](PROOF.md) for the quantifiers, proofs and numerical
limitations. The reductions address [Step 16](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/42f7a7c53f36b457914ee117de7a1a465633b998/paper/details.tex#L514-L524)
on strictly ordered supports. They do not construct the physical
estimates, prove feasibility at all accuracies, or choose an extension
on the diagonals. The applications to `Paper.SuperYangMills` still use
the other inputs of the reconstruction theorem, including Euclidean
data, the symmetry laws and `ShortDistance`. No claim on the mass gap
or change to the score or acceptance ledger.

## Reproduce

We use the frozen adjoint overlap project from [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639)
and the framework of Hope7Happiness and Claude Opus 5.6 through
[#2242](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2242), including the Step 16 diagonal sequence of
Renko6626. These are research inputs.
They need not be on the current main branch.

From the repository root with both commits available, use Bash and
a fresh scratch directory. Fetch missing PR refs first if necessary. Set
`MATH` to a separate Mathlib checkout at
`81a5d257c8e410db227a6665ed08f64fea08e997` with its binary cache
(`lake exe cache get`). Set `LEAN` to the absolute path to Lean 4.32.0
(`8c9756b28d64`) with `leanchecker` next to it.

```sh
set -euo pipefail
pkg="$PWD/n1/research/target_uniform_order_20261231"
scratch="$(mktemp -d)"
mkdir "$scratch/research"
git archive 87a4bc7edd4cc822a08ee714a90d0248bde90756 \
  n1/research/target_reconstruction_20261230 \
  n1/research/overlap_step16_lean_20261230/interface/DiagonalSequence.lean |
  tar -xf - -C "$scratch/research"
git archive 42f7a7c53f36b457914ee117de7a1a465633b998 formal | tar -xf - -C "$scratch"
cd "$scratch"
git clone -q https://github.com/yang-mills-group/OpenAI-chiral-20261115 upstream
git -C upstream checkout -q 986dd35e0c0c930b90b0cd5886fb066ff7126be0
python3 -IB -W error formal/port.py assemble upstream project
python3 -IB -W error "$pkg/verify.py" --sources-only --project project --research research
python3 -IB -W error "$pkg/verify.py" --project project --research research \
  --mathlib "$MATH" --lean "$LEAN" --jobs 80 --out exact161
```

[verify.py](verify.py) hashes the [local inventory](SHA256SUMS) and
[458 upstream inputs](upstream.tsv), checks the exact root closure,
and rebuilds in a new directory with `-j1 --trust=0` per process.
`--sources-only` checks only the trees supplied. We rely on the external
Mathlib build cache and check its manifest. Add `--fresh` with a new
output path for replay of the whole transitive import closure of the client.

The stock run passed for 525 modules (28 assembled, 430 research
inputs, 66 local modules and the client), 21 type checks and
[205 axiom queries](declarations.tsv). Only `propext`, `Classical.choice`
and `Quot.sound` are permitted. Local kernel replay includes the
66 modules, the client and `Paper.TargetTests`. A second build with
explicit matrix entry lemmas produced byte-identical local objects.
See the [diagnostics](PROOF.md#diagnostics) for the upstream simplifier
messages and the separate replay commands.
