# Step 21(b). Supercharges on almost every sector and on the average

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
[lattice construction #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Guo Shaoyang (guoshaoyang-pku) is the human operator. OpenAI GPT-6.3 Astra
(Codex) wrote and tested this contribution.


## Result

[Result.lean](TargetSectorTransfer/Result.lean) proves
`TargetReconstruction.SectorTransfer.sectorCharges : TargetReconstruction.SectorCharges`
from the [pinned statement](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e5463075cfd7de2701adae9654f066f3ff39c7e4/n1/research/target_reconstruction_20261230/TargetReconstruction/Statements/Sectors.lean).
This includes the supplied adjoint variation, all labels and the full smooth domain.
[Equivalence.lean](TargetSectorTransfer/Equivalence.lean) proves the converse
for existence with the **same** two variations. With `Wightman` and `Regular`,
countable spanning labels and any `Decomposes`, the average carries charges
exactly when almost every sector does. For fixed variations both charge
families are [unique](TargetSectorTransfer/Unique.lean). No measurability of
an operator family is required.

[Charged.lean](TargetSectorTransfer/Charged.lean) starts earlier. Given countable
spanning labels, `Euclidean`, `WardLaws` and the three clauses of
[PointBrackets](TargetSectorTransfer/Points.lean), it constructs a regular
continuation, a decomposition, and charges with the adjoint variation given
by `Ops` on the average and almost every sector. See the five precise type
checks in [Check.lean](Check.lean) and the [proof guide](PROOF.md).

**Boundary.** This is a proof of the abstract transfer, conditional on the
hypotheses in the statement. We have no construction here of the Euclidean
functions of the lattice theory, no proof of those Ward or point identities
for the physical limit, and no identification of the charges with integrated
currents. No conclusion on the mass gap, the score or the full
`Paper.SuperYangMills` target. Do not feed reconstruction back into a
hypothesis needed earlier to obtain its own Euclidean input.

## Reproduce

Use the adjoint overlap inputs of [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639)
and [#2211](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2211). These are frozen research
dependencies, separate from the checkout of this directory. The framework,
including the Ward, continuation, sector, and charge extension arguments,
is by Hope7Happiness and Claude Opus 5.6. We adapt the word argument in
`ChargeExtension.Core`, recording the action on the specified vacuum.

From the repository root with the two input commits available, an example
using Bash and a fresh scratch directory follows. Fetch the PR refs first
if needed. `MATH` is a separate Mathlib checkout at
`81a5d257c8e410db227a6665ed08f64fea08e997` with its binary cache
(`lake exe cache get`). `LEAN` is the absolute path to Lean 4.32.0
(`8c9756b28d64`) with `leanchecker` next to it.

```sh
set -euo pipefail
pkg="$PWD/n1/research/target_sector_transfer_20261231"
scratch="$(mktemp -d)"
mkdir "$scratch/ward"
git archive e5463075cfd7de2701adae9654f066f3ff39c7e4:n1/research/target_reconstruction_20261230 |
  tar -xf - -C "$scratch/ward"
git archive 42f7a7c53f36b457914ee117de7a1a465633b998 formal | tar -xf - -C "$scratch"
cd "$scratch"
git clone -q https://github.com/yang-mills-group/OpenAI-chiral-20261115 upstream
git -C upstream checkout -q 986dd35e0c0c930b90b0cd5886fb066ff7126be0
python3 -IB -W error formal/port.py assemble upstream project
python3 -IB -W error "$pkg/verify.py" --sources-only --project project --ward ward
python3 -IB -W error "$pkg/verify.py" --project project --ward ward \
  --mathlib "$MATH" --lean "$LEAN" --jobs 36 --out exact151
```

[verify.py](verify.py) hashes [the package](SHA256SUMS) and
[the exact import closure](upstream.tsv), copies the inputs into a new
directory, builds from sources with `-j1 --trust=0` per process, and checks
the [62 axiom answers](declarations.tsv). Without external arguments
`--sources-only` only checks this package. The verifier uses the external
Mathlib cache and checks the manifest, not all of its binary contents.

The stock build passed with 381 modules (28 assembled, 332 from the
reconstruction tree, 20 here and the client), all five type checks and the
62 queries. The only permitted axioms were `propext`, `Classical.choice`
and `Quot.sound`. All local modules, the client and `Paper.TargetTests`
passed separate local kernel replay. See the [diagnostic note](PROOF.md#diagnostics)
for the stock simplifier messages and the second build. Add `--fresh` with
another empty output path to replay the client's full transitive dependencies.
