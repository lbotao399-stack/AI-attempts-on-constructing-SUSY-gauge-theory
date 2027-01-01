# Step 22. Short-distance tests for the average vacuum

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
[lattice construction #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Guo Shaoyang (guoshaoyang-pku) is the human operator. OpenAI GPT-6.3 Astra
(Codex) wrote and tested this contribution.


## Result

[Step 22](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/42f7a7c53f36b457914ee117de7a1a465633b998/paper/details.tex#L585-L604)
uses two features of the theory. A fixed pair of conjugate bilinears
retains a logarithm in its two-point function. Four fermionic composites
violate Wick's identity. Both must persist in a common vacuum sector.

We prove the original [ShortDistance](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/87a4bc7edd4cc822a08ee714a90d0248bde90756/n1/research/target_reconstruction_20261230/TargetReconstruction/Statements/AverageInputs.lean#L30-L50)
from any of three sets of estimates. The hypotheses on the right of the
table concern **the average**. There is no sectorwise short-distance
hypothesis.

| Theorem | Input in addition to the common scale and coefficient data |
| --- | --- |
| [step22](TargetShortDistance/Witness.lean) | Euclidean data and smeared mean and double-word comparisons for arbitrarily narrow fixed windows |
| [point_short](TargetWindowComparison/Points.lean) | Regularity off diagonals and uniform comparisons of ordinary and reflected kernels on fixed compact sets |
| [lattice_short](TargetWindowComparison/FiniteRoot.lean) | The original lattice limit, off-diagonal regularity, target labels and comparisons of finite sums of `Paper.latticeCorrelation` |

[step22_sector](TargetShortDistance/Witness.lean) and
[point_sectors](TargetWindowComparison/Points.lean) yield both conclusions
almost everywhere in **any** supplied decomposition of a Wightman continuation.
[lattice_root](TargetWindowComparison/FiniteRoot.lean) uses the average
theorem to reach `Paper.SuperYangMills` conditionally. The exact types,
including all other inputs, are checked in [Check.lean](Check.lean).
See [PROOF.md](PROOF.md) for the sign conventions and order of limits.

**Open.** We do not prove the physical comparison estimates, the asymptotic
law for the ordered product of charged matrices, or the existence and
properties of the continuum limit. The root still requires countable
spanning labels, the full `LatticeLimit`, `Euclidean`, `TargetLabels`,
`LabelLaws` and `UpperFluxLaws`. In particular, evaluating the free kernels at
separated points does not prove that the interacting lattice correlations
approach them. No claim on the mass gap, the acceptance ledger or the score.

## Reproduce

We use the frozen adjoint overlap project from [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639)
and the framework of Hope7Happiness and Claude Opus 5.6 through
[#2242](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2242), including the Step 16 diagonal sequence of
Renko6626. The free color-contraction calculation comes from
[#2080](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2080) by lbotao399-stack. These are research inputs.
They need not be on the current main branch.

From the repository root with the three commits available, use Bash and
a fresh scratch directory. Fetch missing PR refs first if necessary. Set
`MATH` to a separate Mathlib checkout at
`81a5d257c8e410db227a6665ed08f64fea08e997` with its binary cache
(`lake exe cache get`). Set `LEAN` to the absolute path to Lean 4.32.0
(`8c9756b28d64`) with `leanchecker` next to it.

```sh
set -euo pipefail
pkg="$PWD/n1/research/target_short_distance_20261231"
scratch="$(mktemp -d)"
mkdir "$scratch/research"
git archive 87a4bc7edd4cc822a08ee714a90d0248bde90756 \
  n1/research/target_reconstruction_20261230 \
  n1/research/overlap_step16_lean_20261230/interface/DiagonalSequence.lean |
  tar -xf - -C "$scratch/research"
src=n1/research/post100_actual_physical_source99_20261230
git archive 2dd58d6a1e96f835ad6b7f76188d7284cd9dc1f9 \
  "$src/Step22FreeColorKernel.lean" "$src/Step22AuthorSpinKernelMinimal.lean" |
  tar -xf - -C "$scratch/research"
git archive 42f7a7c53f36b457914ee117de7a1a465633b998 formal | tar -xf - -C "$scratch"
cd "$scratch"
git clone -q https://github.com/yang-mills-group/OpenAI-chiral-20261115 upstream
git -C upstream checkout -q 986dd35e0c0c930b90b0cd5886fb066ff7126be0
python3 -IB -W error formal/port.py assemble upstream project
python3 -IB -W error "$pkg/verify.py" --sources-only --project project --research research
python3 -IB -W error "$pkg/verify.py" --project project --research research \
  --mathlib "$MATH" --lean "$LEAN" --jobs 42 --out exact155
```

[verify.py](verify.py) hashes the [local inventory](SHA256SUMS) and
[460 upstream inputs](upstream.tsv), checks the exact root closure,
and rebuilds in a new directory with `-j1 --trust=0` per process.
`--sources-only` checks only the trees supplied. We rely on the external
Mathlib build cache and check its manifest. Add `--fresh` with a new
output path for replay of the whole transitive import closure of the client.

The stock run passed with 521 modules (28 assembled, 432 research
inputs, 60 local modules and the client), eleven type checks and
[384 axiom queries](declarations.tsv). Only `propext`, `Classical.choice`
and `Quot.sound` are permitted. Local kernel replay passed for all 60
modules, the client and `Paper.TargetTests`. The two independent builds
produced identical local objects. See the [diagnostics](PROOF.md#diagnostics)
for the recoverable messages in the unmodified upstream test file.
