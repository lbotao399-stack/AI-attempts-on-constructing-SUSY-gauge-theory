# Target root in Lean without `AuxiliaryPositive`: `#2573` + `#2534`/`#2474`/`#2431`

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang (guoshaoyang-pku) is the human operator. This tiny Lean 4.32
composition package stacks directly on PR
[#2534](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2534)
(`9b1c47d3a4f2f26f78db13520eb951eb6d2a2c15`, which contains
[#2474](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2474)
`ce1e044d95d4308c134fb5efb57f04cf1ebc1870` and
[#2431](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2431)
`cbc66fd4d75c45d9992fcab77b70416b4e11fa8b`) and follows the split-commit
precedent of PR
[#2465](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2465):
it does not duplicate `#2573`, `#2440`, `#2474`, or `#2534` files, and
instead pins their exact commits in `upstream.tsv` and the `Reproduce`
instructions below. Verified on `pro5kvrdma4` with Lean 4.32.0
(`8c9756b28d64`, `--trust=0`, `-DwarningAsError=true` on both local
modules).

## Result

[TargetNoAuxRoot/NoAuxRoot.lean](TargetNoAuxRoot/NoAuxRoot.lean)
composes our closed Lean proof of `TargetReconstruction.AuxiliaryPositive`
(`TargetAuxiliaryPositive.auxiliaryPositive_proved` from PR
[#2573](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2573),
closing all 8/8 unclaimed statements of PR
[#2440](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2440))
with the root and positivity theorems of `#2431`, `#2474`, and `#2534`,
completely eliminating the `AuxiliaryPositive` premise from every root
theorem in a **1,191-module** self-contained from-source Lean 4.32.0
closure.

The headline thinnest root theorem is:

```lean
theorem TargetNoAuxRoot.superYangMills_of_reducedCoreInputs_noAux :
    Nonempty TargetProductBridge.ReducedCoreInputs → Paper.SuperYangMills
```

### Exported theorems and exact-type checks

All 8 declarations listed in [declarations.tsv](declarations.tsv) are
type-checked verbatim in [Check.lean](Check.lean) and depend strictly on
standard Lean axioms within `{propext, Classical.choice, Quot.sound}`:

| Declaration | Source | Exact Lean signature |
| --- | --- | --- |
| `TargetAuxiliaryPositive.auxiliaryPositive_proved` | `#2573` (re-exported check) | `TargetReconstruction.AuxiliaryPositive` |
| `TargetNoAuxRoot.positiveFromTwo_noAux` | `#2474` `positiveFromTwo` | `∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (d : ℝ) (c : SU2 → ℝ) (β : ℕ → ℝ) (N : ℕ → ℕ+) (F : ∀ n, SiteFields o (N n)) (S : Word V → ℂ) (β' u m : ℕ → ℕ → ℝ) (Y : ℕ → ∀ n, V → Test → GaugeField (N n * 2) → Grassmann (N n)), 0 < d → IsCutoff c → (∀ᶠ n in atTop, Even (N n).val) → (∀ t, ∀ᶠ n in atTop, 0 ≤ u t n) → (∀ w, Separate d w → Tendsto (fun n => (F n).value d (β n) c w) atTop (𝓝 (S w))) → PastFields d N Y → Compared o d c β N F β' u m Y → Positive o d S` |
| `TargetNoAuxRoot.reflectionFromComparison_noAux` | `#2431` `reflectionFromComparison` | `∀ (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ) (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) (X : RawArray p N Z) (m : ℕ), IsCutoff c → 0 < p m → (∀ᶠ n in atTop, Even (N m n).val) → X.Comparison c β m → ∀ φ S, StrictMono φ → X.CutoffLimit c β φ S → ∀ k (a : Fin k → ℂ) (w w' : Fin k → Word X.R), (∀ i, Separate (p m) (w i) ∧ ∀ e ∈ w i, ∀ x ∈ tsupport e.2, -(p m / 2) < x 3 ∧ x 3 < 0) → (∀ i, List.Forall₂ (fun e e' => e'.1 = X.θ • e.1 ∧ ∀ x, e'.2 (flip x) = conj (e.2 x)) (w i) (w' i).reverse) → ∃ r : ℝ, 0 ≤ r ∧ ∑ i, ∑ l, conj (a i) * a l * S m (w' i ++ w l) = r` |
| `TargetNoAuxRoot.rootFromRemaining_noAux` | `#2431` `rootFromRemaining` | `Nonempty RemainingInputs → Paper.SuperYangMills` |
| `TargetNoAuxRoot.rootFromProducts_noAux` | `#2474` `rootFromProducts` | `Nonempty (CoreInputs fun a => a.Products) → Paper.SuperYangMills` |
| `TargetNoAuxRoot.arrayCore_root_noAux` | `#2474` `ArrayCore.root` | `{c : SU2 → ℝ} → {p : ℕ → ℝ} → {N : ℕ → ℕ → ℕ+} → {β : ℕ → ℕ → ℝ} → {e : ℕ → ℝ} → (A : ArrayCore c p N β e) → A.Products → Tendsto e atTop (𝓝 0) → IsCutoff c → (∀ m, 0 < p m) → Tendsto p atTop atTop → (∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ) → (∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop) → (∀ m, Tendsto (β m) atTop atTop) → (∀ m, ∀ᶠ n in atTop, Even (N m n).val) → Paper.SuperYangMills` |
| `TargetNoAuxRoot.superYangMills_of_reducedCoreInputs_noAux` | `#2534` `superYangMills_of_reducedCoreInputs` | `Nonempty TargetProductBridge.ReducedCoreInputs → Paper.SuperYangMills` |
| `TargetNoAuxRoot.superYangMills_of_arbitrarySchedule_array_noAux` | `#2534` `superYangMills_of_arbitrarySchedule_array` | `(S : TargetProductBridge.ArbitrarySchedule) → {e : ℕ → ℝ} → Tendsto e atTop (𝓝 0) → TargetProductBridge.ReducedArrayCore S.c S.p S.N S.β e S.cutoff S.period S.periods S.sites S.coupling → Paper.SuperYangMills` |

### Note on `bareDiff` inside `ReducedCoreInputs`

Following the review note on PR
[#2534](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2534#issuecomment-8252768934):
inside `ReducedCoreInputs` (via `ReducedArrayCore`), the field
`bareDiff : BareCentralDiff p N mix` constrains the mixing map `mix`
**together with** `turns : ∀ m n A B, RightAngle A B → CommutesAt A B (mix m n)`.
The difference operator `D` is a single map shared across all periods and
cutoffs, whereas `mix` depends on both `(m, n)` and need not commute with
the lattice step unless chosen compatibly (for instance, on paper, by
extending equivariant field maps to `L ⊗ ℂ[∂₁,…,∂₄]` using centred
differences and taking `mix = F' ∘ P`; that construction is not in Lean).

## Scientific scope and limitations (conditional)

All 7 auxiliary-free theorems remain **conditional**. Discharging
`TargetReconstruction.AuxiliaryPositive` removes only the **exact**
auxiliary-integral reflection positivity hypothesis of Step 5. It does
**not** discharge the open analytic and physical estimates remaining in
`ReducedCoreInputs`, `CoreInputs`, `RemainingInputs`, or
`positiveFromTwo` / `reflectionFromComparison`, including:

- `MarkedOrders` / `ProductBounds` (even-parity uniform order bounds),
- `Compared` and `RawArray.Comparison.close` (Step 5 approximate cutoff-error comparison),
- RG / uniform bounds (`estimates`, `words`, `many`),
- Ward laws (`conserved`, `upper`, `lower`, `flux`, `variation`, `algebra`, `momentum`),
- `NullReference` and `bareDiff` / `turns` compatibility,
- `Approximated` and Step 22 `ShortDistance` (`interaction`),
- `energy` / `cutoff` / `period` limit hypotheses and remaining `LimitData` clauses.

Accordingly, this PR does **not** claim unconditional
`Paper.SuperYangMills`, full Step 5 `T` credit, completion of
[#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639),
a mass gap, any score change, or any acceptance ledger update.

## Split-commit provenance

[upstream.tsv](upstream.tsv) pins **1,189** upstream modules
(`1,089` `research/` + `100` `project/`), with zero files duplicated from
upstream PRs inside this directory:

- **1,059 `#2474` base `research/` modules** — read from this branch's
  PR `#2534` base commit `9b1c47d3a4f2f26f78db13520eb951eb6d2a2c15`
  (paths listed in
  `n1/research/target_product_bridge_20261231/upstream.tsv`):
  `855` `target_reconstruction_20261230`, `66`
  `target_uniform_order_20261231`, `61`
  `target_product_readings_20261231`, `41`
  `target_product_periods_20261231`, `10`
  `native_referee_source_packet109_20261230`, `7`
  `native_referee_source_packet112_20261230`, `5`
  `overlap_actual_source_20261231`, `4`
  `native_referee_source_packet108_20261230`, `4`
  `native_referee_source_packet110_20261230`, `4`
  `reconstruction_leaves_20261230`, `1` `gap_of_theory_20261227`, and
  `1` `overlap_step16_lean_20261230` (`Step16Prep.DiagonalSequence`).
- **4 `#2534` `TargetProductBridge/*` modules** — from
  `9b1c47d3a4f2f26f78db13520eb951eb6d2a2c15` under
  `n1/research/target_product_bridge_20261231/TargetProductBridge/`.
- **11 `#2573` `TargetAuxiliaryPositive/*` modules + 12 `#2573` helpers** —
  from `b6c4c115a0c4139f5a93af20bac60b8fd5f05dd9` under
  `n1/research/target_auxiliary_positive_20261231/`
  (`TargetAuxiliaryPositive/` omits unused `IntegralPositivity.lean`;
  `research/` supplies 12 of the 14 helpers, omitting unused
  `MidpointCrossing432.lean` and `MidpointFlow432.lean`). Note that 10 of
  these 12 helpers also exist byte-identically in `9b1c47d3a` (9 under
  `overlap_actual_source_20261231` and `ActualWilsonHeatRows.lean` under
  `native_referee_source_packet213_20261231`), while
  `ActualMidReflection.lean` and `FineWilsonFactor.lean` come solely
  from `#2573`.
- **3 `#2440` `TargetReconstruction` modules** — from
  `699cc013d23caaace58102a30652613a2e3c615f` under
  `n1/research/target_reconstruction_20261230/`:
  `TargetReconstruction/Auxiliary/Integrand.lean`,
  `TargetReconstruction/Auxiliary/Split.lean`, and
  `TargetReconstruction/Statements/AuxiliarySplit.lean`.
- **100 `#1639` `project/` modules** (`37` `Paper.*` and `63` `YM.*`) —
  assembled from
  [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639)
  (`42f7a7c53f36b457914ee117de7a1a465633b998`) and upstream
  `OpenAI-chiral-20261115` (`986dd35e0c0c930b90b0cd5886fb066ff7126be0`),
  matching `#2534`'s `upstream.tsv` `100/100`.

`TargetReconstruction/Statements/Auxiliary.lean` is byte-identical
(`ae77e94bb767d81dd5d9852d1ec1e96967c77c409132f2f3430c5034325e4730`) across
all five commits: `#2440` (`699cc013d`), `#2431` (`cbc66fd4d`), `#2474`
(`ce1e044d9`), `#2534` (`9b1c47d3a`), and `#2573` (`b6c4c115a`).

## Reproduce

From a clone with commits `9b1c47d3a4f2f26f78db13520eb951eb6d2a2c15`,
`b6c4c115a0c4139f5a93af20bac60b8fd5f05dd9`,
`699cc013d23caaace58102a30652613a2e3c615f`, and
`42f7a7c53f36b457914ee117de7a1a465633b998` fetched, set `MATH` to a
Mathlib checkout at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest
SHA256
`015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`) with
its binary cache (`lake exe cache get`), and set `LEAN` to Lean 4.32.0
(`8c9756b28d64`) with `leanchecker` alongside it:

```sh
set -euo pipefail
repo="$PWD"
pkg="$repo/n1/research/target_no_aux_root_20261231"
scratch="$(mktemp -d)"

# 1. Assemble project/ from #1639 + upstream chiral repo
git archive 42f7a7c53f36b457914ee117de7a1a465633b998 formal | tar -xf - -C "$scratch"
cd "$scratch"
git clone -q https://github.com/yang-mills-group/OpenAI-chiral-20261115 upstream
git -C upstream checkout -q 986dd35e0c0c930b90b0cd5886fb066ff7126be0
python3 -IB -W error formal/port.py assemble upstream project

# 2. Split-commit archive for research178/ (#2534/#2474 + #2573 + #2440)
mkdir -p c2534 c2573 c2440 research178
git -C "$repo" archive 9b1c47d3a4f2f26f78db13520eb951eb6d2a2c15 n1/research | tar -xf - -C c2534
git -C "$repo" archive b6c4c115a0c4139f5a93af20bac60b8fd5f05dd9 n1/research/target_auxiliary_positive_20261231 | tar -xf - -C c2573
git -C "$repo" archive 699cc013d23caaace58102a30652613a2e3c615f \
  n1/research/target_reconstruction_20261230/TargetReconstruction/Auxiliary/Integrand.lean \
  n1/research/target_reconstruction_20261230/TargetReconstruction/Auxiliary/Split.lean \
  n1/research/target_reconstruction_20261230/TargetReconstruction/Statements/AuxiliarySplit.lean \
  | tar -xf - -C c2440

PKG="$pkg" python3 -IB -W error - <<'PY'
import os, shutil
from pathlib import Path

pkg = Path(os.environ["PKG"])
c2534 = Path("c2534")
c2573 = Path("c2573/n1/research/target_auxiliary_positive_20261231")
c2440 = Path("c2440/n1/research/target_reconstruction_20261230")
out = Path("research178")

u2534 = {}
for line in (c2534 / "n1/research/target_product_bridge_20261231/upstream.tsv").read_text().splitlines():
    mod, _, rel = line.split("\t")
    if rel.startswith("research/"):
        u2534[mod] = c2534 / rel.split("/", 1)[1]

for line in (pkg / "upstream.tsv").read_text().splitlines():
    mod, _, upath = line.split("\t")
    if not upath.startswith("research/"):
        continue
    sub = upath.split("/", 1)[1]
    if mod in u2534:
        src = u2534[mod]
    elif mod.startswith("TargetProductBridge."):
        src = c2534 / "n1/research/target_product_bridge_20261231" / sub
    elif mod.startswith("TargetAuxiliaryPositive."):
        src = c2573 / sub
    elif (c2573 / "research" / sub).is_file():
        src = c2573 / "research" / sub
    else:
        src = c2440 / sub
    dst = out / sub
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(src, dst)
PY

# 3. Verify sources and build
python3 -IB -W error "$pkg/verify.py" --sources-only --project project --research research178
python3 -IB -W error "$pkg/verify.py" --project project --research research178 \
  --mathlib "$MATH" --lean "$LEAN" --jobs 160 --out exact178
```

For the explicit-entry build with full transitive `--fresh` kernel
replay in a single run, pass
`--out proof178 --explicit-entries --fresh`.

## Verified receipts

[verify.py](verify.py) (SHA256
`54045b3a11024278abdbaeeb6d26f8996271853266191821b7d269a354fbafb2`)
hashes the [local inventory](SHA256SUMS) (`MANIFEST` SHA256
`a2631ffa6f5ca8b9e7e0e9724f1cbf3c330f472e852f3bd46ba520bf2fc8b8e3`:
`TargetNoAuxRoot/NoAuxRoot.lean`
`a57ed2db3f377963b0ec671ecdcc5d73c1a9770b9a83122e8e70ec152c96c615`,
`Check.lean`
`3c40e005af885742ded324ac2aee2eb8b7ac7676ac1d0c14493f0569f8bff184`,
`declarations.tsv`
`cbb02572db3b8b0cc0cdf3ca8a5653d8695452c335c81e12e6c51fa79a97d33b`,
`upstream.tsv`
`e6478731515977b3763b5a6c2f888b0b9ee2cb458906b0f3424905df5235e7c1`) and
all **1,189** upstream inputs, checks the exact **1,191-module**
from-source root closure of `Check`, and compiles every module in a
fresh output directory with `lean -j1 --trust=0`, `-DautoImplicit=false`
on `Paper.*`/`YM.*`, and `-DwarningAsError=true` on both local modules
(`TargetNoAuxRoot.NoAuxRoot` and `Check`).

- **Inventory**: **1,191-module** closure (`2` local + `1,089`
  `research178/` + `100` `project/*`), **8 exact-type client checks** in
  [Check.lean](Check.lean), **8/8 axiom queries** in
  [declarations.tsv](declarations.tsv) strictly within
  `{propext, Classical.choice, Quot.sound}`. Zero forbidden tokens
  (`sorry`, `admit`, `axiom`, `unsafe`, `opaque`, `partial`,
  `native_decide`, `sorryAx`) in code.
- **Stock build (`exact178`)**: passed in `6:15.32` wall clock
  (`--jobs 160` on `pro5kvrdma4`, exit 0, max RSS `7312452` KiB, local
  replay PASS; `exact178/SHA256SUMS` SHA256
  `8f75dc8ef77910d5de062df554d71371e1cccc4f1b111be7aa502d0118c6fe35`).
  Unmodified upstream `Paper.TargetTests` emitted the same `108`
  recoverable simplifier diagnostics (`Lean.Expr.appArg!` / `appFn!`)
  and passed `leanchecker -v Paper.TargetTests` with
  `LEAN_ABORT_ON_PANIC=1`.
- **Standalone `--fresh` kernel replay (`kernel-exact178`)**:
  `leanchecker -v --fresh Check` with `LEAN_ABORT_ON_PANIC=1` passed in
  `22:02.64` wall clock (exit 0, max RSS `8894708` KiB,
  `replaying Check with --fresh`, zero `PANIC`/`error:`/`sorry`;
  `RECEIPT` SHA256
  `751e2d3b34a75f78ca84d3028568c5e3980de7b2f4dccf803545ac4ed9db3b1a`).
- **Explicit-entry build + `--fresh` kernel replay (`proof178 --explicit-entries --fresh`)**:
  rebuilt all 1,191 modules with `--explicit-entries --fresh` (confining
  the two explicit-entry `simp` rewrites in `Paper.TargetTests` to the
  temporary scratch tree) with `LEAN_ABORT_ON_PANIC=1`, zero panic
  diagnostics, and full transitive `--fresh` kernel replay passing in
  `28:13.58` wall clock (`--jobs 160`, exit 0, max RSS `8895000` KiB;
  `proof178/SHA256SUMS` SHA256
  `6a49fd25627f53b4983f1378a07256a575302988a895734673bf5de0cc519e1f`).
- **Joint run wall clock**: `1702s` (`28m22s`).
- **Object equivalence**: **2/2** local `.olean` objects and
  **1,190/1,191** closure `.olean` objects matched byte-for-byte between
  `exact178` and `proof178`:
  - `TargetNoAuxRoot/NoAuxRoot.olean`
    `c2b0dd797dbe978a975c570258a954b312170ceb5d9d4992dec2107bb80ffffc`
  - `Check.olean`
    `9bee449278aed9253285fdd522266e8ee6e5566d26c5174df36a9c936ebc2ace`
  - Sole difference: `Paper/TargetTests.olean` (stock
    `a5c81bbe9394614fe3eaca5c0203037efce2164a9fef85f2a8fcb02cb64a6307` vs
    explicit-entry
    `ec4d0857f8eaa5aca4867650d2f88b488a5e63ba8845aceaf59862b3bb886851`).
