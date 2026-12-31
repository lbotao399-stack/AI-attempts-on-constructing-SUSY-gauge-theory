# Step 22. From the ordered charged columns to the logarithmic pair

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
[lattice construction #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Guo Shaoyang (guoshaoyang-pku) is the human operator. OpenAI GPT-6.3 Astra
(Codex) wrote and tested this contribution.

## What changes

The earlier [Step 22 calculation](../target_short_distance_20261231/README.md)
requires a running charged block with an invertible normalized limit.
Here the starting data are the real signed exchange blocks on a fixed
trajectory and the terminal readout on selected levels. We recover
the running block, including its order of multiplication, from these
data. Its limit need not be a scalar.

* [Schedule](TargetChargedProduct/Schedule.lean) proves both
  β/log(1/r) → 3/π² and convergence of the ordered product divided
  by β to a matrix of nonzero determinant.
* [Selection](TargetChargedProduct/Source.lean) proves that the block
  used in the earlier calculation agrees entry by entry with the
  literal inverse-column readout. The terminal estimate is needed
  only along the chosen cofinal sequence.
* [Point and lattice tests](TargetChargedProduct/Result.lean)
  give `ShortDistance`, the interaction clause on the average.
  [The conditional root](TargetChargedProduct/Application.lean)
  ends in the unchanged `Paper.SuperYangMills`.
* [A counterexample](TargetChargedProduct/Sharpness.lean) has the exact
  scalar slope, zero logarithmic error on every interval and individual
  blocks tending to one. Every convergent cofinal subsequence of the
  normalized products has singular limit.

[Proof guide](PROOF.md) · [external type checks](Check.lean) ·
[declarations](declarations.tsv)

## Inputs left to prove

The arithmetic and matrix arguments take the stationary estimate, the
fitted band, the lower bounds on both eigenvalues and two **uniform
interval** estimates as hypotheses. The estimates must hold for the
same trajectory and source units. The construction also needs the
terminal smallness estimates, tracking the physical column in the
actual source law, and the short-distance comparisons for the charged
and fermionic profiles. The latter still include the reflected
eight-point test.

The root additionally takes the lattice limit, countable span,
Euclidean axioms, target labels, label laws and upper flux laws.
No physical identification, full construction, mass gap or scoring
change is claimed here.

## Reproduce

We use the frozen adjoint overlap project from [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639)
and the framework of Hope7Happiness and Claude Opus 5.6 through
[#2242](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2242), including the Step 16 diagonal sequence of
Renko6626. The free color-contraction calculation comes from
[#2080](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2080) by lbotao399-stack. The short-distance client and its two
comparison interfaces are the exact sources in [#2272](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2272)
at `e3a14e1f2`. These are research inputs.
They need not be on the current main branch.

From the repository root with the four commits available, use Bash and
a fresh scratch directory. Fetch missing PR refs first if necessary. Set
`MATH` to a separate Mathlib checkout at
`81a5d257c8e410db227a6665ed08f64fea08e997` with its binary cache
(`lake exe cache get`). Set `LEAN` to the absolute path to Lean 4.32.0
(`8c9756b28d64`) with `leanchecker` next to it.

```sh
set -euo pipefail
pkg="$PWD/n1/research/target_charged_product_20261231"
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
s=n1/research/target_short_distance_20261231
git archive e3a14e1f270f5eb3060287c82e83a8a4f627b3b2 \
  "$s/TargetShortDistance" "$s/TargetWindowComparison" |
  tar -xf - -C "$scratch/research"
git archive 42f7a7c53f36b457914ee117de7a1a465633b998 formal | tar -xf - -C "$scratch"
cd "$scratch"
git clone -q https://github.com/yang-mills-group/OpenAI-chiral-20261115 upstream
git -C upstream checkout -q 986dd35e0c0c930b90b0cd5886fb066ff7126be0
python3 -IB -W error formal/port.py assemble upstream project
python3 -IB -W error "$pkg/verify.py" --sources-only --project project --research research
python3 -IB -W error "$pkg/verify.py" --project project --research research \
  --mathlib "$MATH" --lean "$LEAN" --jobs 42 --out exact156
```

[verify.py](verify.py) hashes the [local inventory](SHA256SUMS) and
[520 upstream inputs](upstream.tsv), checks the exact root closure,
and rebuilds in a new directory with `-j1 --trust=0` per process.
`--sources-only` checks only the trees supplied. We rely on the external
Mathlib build cache and check its manifest. Add `--fresh` with a new
output path for replay of the whole transitive import closure of the client.

The stock build passed with 548 modules (28 assembled, 492 research
inputs, 27 new modules and the client), eight external type checks and
124 axiom queries. The verifier permits only `propext`, `Classical.choice`
and `Quot.sound`. Local replay and separate fresh replays of the root
passed. See [diagnostics](PROOF.md#diagnostics) for the upstream
simplifier messages, the second configuration and object comparison.
