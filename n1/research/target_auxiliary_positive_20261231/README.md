# Step 5 in Lean: prove `TargetReconstruction.AuxiliaryPositive` (all 8/8 `#2440` statements)

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang (guoshaoyang-pku) is the human operator. This Lean 4.32
package stacks directly on PR
[#2440](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2440)
(`origin/work/tame-integrand-20261231`, commit
`699cc013d23caaace58102a30652613a2e3c615f`), uses the frozen adjoint
overlap project from
[#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639)
(`42f7a7c53f36b457914ee117de7a1a465633b998`, upstream chiral repo
`986dd35e0c0c930b90b0cd5886fb066ff7126be0`), and was verified on
`pro5kvrdma3` with Lean 4.32.0 (`8c9756b28d64`, `LEAN_ABORT_ON_PANIC=1`,
`--trust=0`, `-DwarningAsError=true`).

## Result

This package proves **all 8/8 unclaimed closed statements** of PR
[#2440](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2440)
(`TargetReconstruction/Statements/AuxiliarySplit.lean`) — plus the
matrix positivity core `MatrixFlow` (G2) — and composes them with
`#2440`'s `tameIntegrand` (L7,
`TargetReconstruction/Auxiliary/Integrand.lean`), `fibre_of`, and
`auxiliaryPositive_of` to close full
**`TargetReconstruction.Step05.Fibre`** and
**`TargetReconstruction.AuxiliaryPositive`** in a fully
`leanchecker --fresh` replayed **125-module** Lean 4.32.0 closure
(`13` local strict `-DwarningAsError=true` modules + `28` `research/`
modules + `84` `project/` modules; **no `Paper.TargetTests`** in the
closure).

| `#2440` Statement | Node | Status | Proved Theorem |
| --- | --- | --- | --- |
| `HeatFlow` | (G1) | **Proved** | `TargetAuxiliaryPositive.heatFlow_proved` ([HeatFlow.lean](TargetAuxiliaryPositive/HeatFlow.lean)) |
| `MatrixFlow` | (G2) | **Proved** | `TargetAuxiliaryPositive.matrixFlow_proved` ([FlowGram.lean](TargetAuxiliaryPositive/FlowGram.lean)) |
| `FlowGram` | (G3) | **Proved** | `TargetAuxiliaryPositive.flowGram_proved` ([FlowGram.lean](TargetAuxiliaryPositive/FlowGram.lean)) |
| `Symmetries` | (L1) | **Proved** | `TargetAuxiliaryPositive.symmetries_proved` ([SymmetriesSeam.lean](TargetAuxiliaryPositive/SymmetriesSeam.lean)) |
| `SeamMove` | (L2) | **Proved** | `TargetAuxiliaryPositive.seamMove_proved` ([SymmetriesSeam.lean](TargetAuxiliaryPositive/SymmetriesSeam.lean)) |
| `HeatSplit` | (L3) | **Proved** | `TargetAuxiliaryPositive.heatSplit_proved` ([HeatSplit.lean](TargetAuxiliaryPositive/HeatSplit.lean), core in [HeatSplitCore.lean](TargetAuxiliaryPositive/HeatSplitCore.lean)) |
| `MassGram` | (L4) | **Proved** | `TargetAuxiliaryPositive.massGram_proved` ([MassBerezinGram.lean](TargetAuxiliaryPositive/MassBerezinGram.lean)) |
| `BerezinGram` | (L5) | **Proved** | `TargetAuxiliaryPositive.berezinGram_proved` ([MassBerezinGram.lean](TargetAuxiliaryPositive/MassBerezinGram.lean)) |
| `HaarGram` | (L6) | **Proved** | `TargetAuxiliaryPositive.haarGram_proved` ([HaarGram.lean](TargetAuxiliaryPositive/HaarGram.lean)) |
| `TameIntegrand` | (L7) | **Proved (upstream `#2440`)** | `TargetReconstruction.Step05.tameIntegrand` (`TargetReconstruction/Auxiliary/Integrand.lean`) |
| `Fibre` | Composition | **Proved** | `TargetAuxiliaryPositive.fibre_proved` ([AuxiliaryPositive.lean](TargetAuxiliaryPositive/AuxiliaryPositive.lean)) |
| `AuxiliaryPositive` | **Step 5 exact part** | **Proved** | `TargetAuxiliaryPositive.auxiliaryPositive_proved` ([AuxiliaryPositive.lean](TargetAuxiliaryPositive/AuxiliaryPositive.lean)) |

All **12** exact-type checks (`11` proved headline theorems plus
`#2440`'s `tameIntegrand`) are verified verbatim in
[Check.lean](Check.lean). All **245/245** exported declarations in
[declarations.tsv](declarations.tsv) depend strictly on axioms within
`{Classical.choice, Quot.sound, propext}`.

### Local module inventory

| Module | Bytes | Lines | Declarations | Role |
| --- | ---: | ---: | ---: | --- |
| [TargetAuxiliaryPositive/GrassmannDeriv.lean](TargetAuxiliaryPositive/GrassmannDeriv.lean) | 29,918 | 653 | 27 | Grassmann left derivation, parity, Gaussian derivative, `gaussian_berezin_unique` |
| [TargetAuxiliaryPositive/IntegralPositivity.lean](TargetAuxiliaryPositive/IntegralPositivity.lean) | 29,154 | 559 | 10 | Supporting matrix measurability and integral positivity helpers |
| [TargetAuxiliaryPositive/CarExp.lean](TargetAuxiliaryPositive/CarExp.lean) | 23,308 | 467 | 21 | `cfc` calculus for `tanh(uH/2)`, `log(cosh(uH/2))`, and CAR exponentials |
| [TargetAuxiliaryPositive/SeamRetiming.lean](TargetAuxiliaryPositive/SeamRetiming.lean) | 22,623 | 514 | 30 | `seamSignMat` retiming (`seam N` to `retimedCut P 3`) and reflection geometry dictionary |
| [TargetAuxiliaryPositive/HaarGram.lean](TargetAuxiliaryPositive/HaarGram.lean) | 18,273 | 367 | 2 | Finite-Gram product-measure positivity transfer and `(L6) haarGram_proved` |
| [TargetAuxiliaryPositive/SymmetriesSeam.lean](TargetAuxiliaryPositive/SymmetriesSeam.lean) | 15,033 | 294 | 5 | `gaussianOn_mul`, `(L1) symmetries_proved`, `(L2) seamMove_proved` |
| [TargetAuxiliaryPositive/HeatFlow.lean](TargetAuxiliaryPositive/HeatFlow.lean) | 30,445 | 637 | 8 | `leftDeriv_eq_grassDeriv`, `heat_gaussianOn`, `(G1) heatFlow_proved` |
| [TargetAuxiliaryPositive/MassBerezinGram.lean](TargetAuxiliaryPositive/MassBerezinGram.lean) | 65,174 | 1,387 | 36 | Graded commutativity, `berezinOn` positivity, `(L4) massGram_proved`, `(L5) berezinGram_proved` |
| [TargetAuxiliaryPositive/FlowGram.lean](TargetAuxiliaryPositive/FlowGram.lean) | 49,310 | 999 | 2 | Lindblad positivity `(G2) matrixFlow_proved` and Grassmann ODE transfer `(G3) flowGram_proved` |
| [TargetAuxiliaryPositive/HeatSplitCore.lean](TargetAuxiliaryPositive/HeatSplitCore.lean) | 99,109 | 1,919 | 84 | Spin-4 identities, `mirrorMat`, `mirror_grassDeriv`, `heat_bondMat_{mid,wrap}` |
| [TargetAuxiliaryPositive/HeatSplit.lean](TargetAuxiliaryPositive/HeatSplit.lean) | 64,837 | 1,218 | 18 | Retimed Wilson block & crossing factorization (`P >= 1`), `(L3) heatSplit_proved` |
| [TargetAuxiliaryPositive/AuxiliaryPositive.lean](TargetAuxiliaryPositive/AuxiliaryPositive.lean) | 1,221 | 39 | 2 | Wires all 8 clauses + `tameIntegrand` into `fibre_proved` and `auxiliaryPositive_proved` |

Note: [AUX_SPLIT_STATUS.md](AUX_SPLIT_STATUS.md) is preserved as the
earlier 95-module build snapshot (`Check174.lean`); the canonical
self-contained verification package here is [verify.py](verify.py),
[Check.lean](Check.lean), [declarations.tsv](declarations.tsv),
[upstream.tsv](upstream.tsv), and [SHA256SUMS](SHA256SUMS) (125-module
closure, 12 client checks, 245 axiom queries).

### Scope and limitations

This package proves **only the exact part of Step 5**
(`TargetReconstruction.Step05.Fibre` and
`TargetReconstruction.AuxiliaryPositive`, i.e., exact reflection
positivity of the auxiliary integral at every even lattice size, cutoff
function, coupling, `u >= 0`, and real mass). It does **not** prove
Step 5's approximate cutoff-error comparison (`Compared` in
`TargetReconstruction/Statements/Auxiliary.lean`, or downstream
`RawArray.Comparison.close` comparison inputs), so this PR does **not**
claim full Step 5 `T` credit, unconditional `Paper.SuperYangMills`,
completion of
[#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639),
a mass gap, any score change, or any acceptance ledger update.

## Helper and upstream provenance

[upstream.tsv](upstream.tsv) pins **112** upstream modules:

- **14 `TargetReconstruction.*` modules**: verified byte-for-byte
  against this branch's PR `#2440` base commit
  `699cc013d23caaace58102a30652613a2e3c615f` under
  `n1/research/target_reconstruction_20261230/` (not duplicated here).
- **84 `project/` modules** (`21` `Paper.*` + `63` `YM.*`, **no
  `Paper.TargetTests`**): verified byte-for-byte against the frozen
  `#1639` assembly (`42f7a7c53f36b457914ee117de7a1a465633b998`,
  upstream chiral repo `986dd35e0c0c930b90b0cd5886fb066ff7126be0`,
  matching the `project/` pins in `target_product_bridge_20261231`).
- **14 helper `.lean` files** copied directly into
  [research/](research/) and verified 14/14 against `upstream.tsv`.
  **12/14 match `origin/main` verbatim**; the other **2/14** have
  minimal Lean 4.32 tactic/formatting adjustments with unchanged theorem
  statements:

| Helper file | Bytes | Lines | SHA-256 | Comparison with `origin/main` |
| --- | ---: | ---: | --- | --- |
| [research/ActualMidReflection.lean](research/ActualMidReflection.lean) | 8,706 | 216 | `fef7f3b77327599880c60faa1bce54cf25b719d9e68ed979f4b611826c0ae0fd` | 9+/9- proof-only Lean 4.32 tactic edits vs `n1/research/native_step05_actual_packing_and_roster_20261231/packing/ActualMidReflection.lean` (statements unchanged) |
| [research/ActualWilsonHeatRows.lean](research/ActualWilsonHeatRows.lean) | 13,509 | 300 | `f509e872125f58513ba9b48819fcf6c31b93b63328e832e50dee1e43de322432` | Exact match: `n1/research/native_referee_source_packet213_20261231/native-verified/ActualWilsonHeatRows.lean` (distinct from the packing copy) |
| [research/Filled432.lean](research/Filled432.lean) | 2,519 | 62 | `ad5976b9f3af37ac76e6756e3d7468e7245df8c9fb00a39d93761e5e23434e23` | Exact match: `n1/research/overlap_actual_source_20261231/auxiliary-midpoint/Filled432.lean` |
| [research/FineBoundaryTopology.lean](research/FineBoundaryTopology.lean) | 7,232 | 162 | `a0990e82c4fa3ae81dd05e91942930ca86f978c8cda5838dd005e1a34bee9b64` | Exact match: `n1/research/overlap_actual_source_20261231/auxiliary-boundary/FineBoundaryTopology.lean` |
| [research/FineCoarseCrossing.lean](research/FineCoarseCrossing.lean) | 7,092 | 161 | `8a90273b59ca0eb6ad9f749b311a0526b0ef1d90d8c4003ea4d24624fa495dff` | Exact match: `n1/research/overlap_actual_source_20261231/auxiliary-boundary/FineCoarseCrossing.lean` |
| [research/FineHaarSplit.lean](research/FineHaarSplit.lean) | 8,471 | 164 | `b84fcd26636a83f994ec0bea8309334f724bb6248882e3ffc40bef622b3d9f06` | Exact match: `n1/research/overlap_actual_source_20261231/auxiliary-boundary/FineHaarSplit.lean` |
| [research/FineReflection.lean](research/FineReflection.lean) | 8,494 | 220 | `1a6cbb99f1da6edbddc6e630d2135e303762de252e216a92c470198e20fa97d3` | Exact match: `n1/research/overlap_actual_source_20261231/auxiliary-boundary/FineReflection.lean` |
| [research/FineReflectionWeight.lean](research/FineReflectionWeight.lean) | 7,223 | 151 | `1f50e736e0b1589d92461ffa8ccfdf5b11f99ecee806ddb49cde295700fe8811` | Exact match: `n1/research/overlap_actual_source_20261231/auxiliary-boundary/FineReflectionWeight.lean` |
| [research/FineWilsonFactor.lean](research/FineWilsonFactor.lean) | 4,433 | 114 | `b0096e6a85282bb4b1ef86a6f2874b42fd6be724ed7015d2b2c51335d2dcea88` | 1+/1- whitespace edit (`0≤slabWeight` → `0 ≤ slabWeight`) vs `n1/research/overlap_actual_source_20261231/auxiliary-boundary/FineWilsonFactor.lean` |
| [research/MidpointCrossing432.lean](research/MidpointCrossing432.lean) | 5,651 | 128 | `13f17ff265d9c45efccebe9a0153939af26138af7e4b71a79c7d526d8102446c` | Exact match: `n1/research/overlap_actual_source_20261231/auxiliary-midpoint/MidpointCrossing432.lean` |
| [research/MidpointFlow432.lean](research/MidpointFlow432.lean) | 4,262 | 89 | `94dd18b246ddc72094571eebed4cd5b6ce1a138270a2ae147295b6a19231001a` | Exact match: `n1/research/overlap_actual_source_20261231/auxiliary-midpoint/MidpointFlow432.lean` |
| [research/NativeCAR432.lean](research/NativeCAR432.lean) | 24,441 | 681 | `c94eedace36ac79c602130960d7340ba36565f2212a4f9ff29b18017ce9f1cb3` | Exact match: `n1/research/overlap_actual_source_20261231/auxiliary-midpoint/NativeCAR432.lean` (and `n1/research/actual_native_spin_and_local_empty_CAR_20261231/NativeCAR432.lean`) |
| [research/NativeFlow432.lean](research/NativeFlow432.lean) | 27,422 | 722 | `01d87573d87b70ee3d315dad5617781e0d332239e81d6f37a8cabab9bf58cb5c` | Exact match: `n1/research/overlap_actual_source_20261231/auxiliary-midpoint/NativeFlow432.lean` |
| [research/ReflectedFineHaar.lean](research/ReflectedFineHaar.lean) | 8,719 | 184 | `f9c7e105db81dcaf37ed7103586f4ebc807543d36d18a65423e21f80ee263f49` | Exact match: `n1/research/overlap_actual_source_20261231/auxiliary-boundary/ReflectedFineHaar.lean` |

`ActualMidReflection.lean` edits only proof tactics for Lean 4.32
(`ZMod.val_injective (N*2 : ℕ+).val`, explicit `change` goals, `rw [..., hs]`,
`simp only [he]`, explicit `Nat.cast_sub` cast, removing redundant `rfl`
and `add_sub_cancel_right`).

## Reproduce

From a checkout of this branch (stacked on PR `#2440`, commit
`699cc013d23caaace58102a30652613a2e3c615f`, with
`42f7a7c53f36b457914ee117de7a1a465633b998` fetched), set `MATH` to a
Mathlib checkout at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest
SHA-256
`015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`) with
its binary cache (`lake exe cache get`). Set `LEAN` to the absolute path
to Lean 4.32.0 (`8c9756b28d64`) with `leanchecker` alongside it.

```sh
set -euo pipefail
repo="$PWD"
pkg="$repo/n1/research/target_auxiliary_positive_20261231"
scratch="$(mktemp -d)"

# Assemble the 84 frozen project/ modules from #1639
git archive 42f7a7c53f36b457914ee117de7a1a465633b998 formal | tar -xf - -C "$scratch"
cd "$scratch"
git clone -q https://github.com/yang-mills-group/OpenAI-chiral-20261115 upstream
git -C upstream checkout -q 986dd35e0c0c930b90b0cd5886fb066ff7126be0
python3 -IB -W error formal/port.py assemble upstream project

# Stage merged research/ tree: 14 shipped helpers + 14 #2440 TargetReconstruction modules
mkdir -p research174
ln -s "$pkg/research/"*.lean research174/
ln -s "$repo/n1/research/target_reconstruction_20261230/TargetReconstruction" research174/TargetReconstruction

# Verify hashes and build + replay in fresh directories
(cd "$pkg" && shasum -a 256 -c SHA256SUMS)
python3 -IB -W error "$pkg/verify.py" --sources-only --project project --research research174
python3 -IB -W error "$pkg/verify.py" --project project --research research174 \
  --mathlib "$MATH" --lean "$LEAN" --jobs 160 --out exact174
```

For full transitive `--fresh` kernel replay in a single run, pass
`--out proof174 --fresh`.

### Verified receipts

[verify.py](verify.py) (SHA-256
`6fd26ea95735a5894127e331f6b23897121f78cf60745a8c2e00e6e8b62c45ba`)
hashes the [local inventory](SHA256SUMS) (`MANIFEST` SHA-256
`98a5fca8b6c9d2de7480d87a70a1d8c4c2dbb370d3c758adc71528f969a09143`) and
all **112** upstream inputs in [upstream.tsv](upstream.tsv) (`14`
helpers + `14` `#2440` `TargetReconstruction.*` + `84` `project/*`,
**no `Paper.TargetTests`**), validates the exact **125-module** root
closure of `Check`, and compiles every module with
`LEAN_ABORT_ON_PANIC=1`, `lean -j1 --trust=0`, `-DautoImplicit=false` on
`Paper.*`/`YM.*`, and `-DwarningAsError=true` on all 13 local modules
(`12` `TargetAuxiliaryPositive.*` + `Check`).

- **Forbidden-token audit**: `0` raw matches and `0` code matches for
  `sorry|admit|axiom|unsafe|opaque|partial|native_decide|sorryAx` across
  all 12 `TargetAuxiliaryPositive/*.lean` files and [Check.lean](Check.lean).
- **Axioms**: **245/245** queries in [declarations.tsv](declarations.tsv)
  strictly within `{Classical.choice, Quot.sound, propext}` (unique sets:
  `{propext, Quot.sound}` and `{Classical.choice, propext, Quot.sound}`).
- **Stock build (`exact174`)**: passed in `5:58.20` wall clock
  (`19:57:22`–`20:03:20+08:00`, `--jobs 160` on `pro5kvrdma3`, exit 0,
  local replay `Check` and `TargetAuxiliaryPositive`, max RSS
  `7,207,076` KB; `exact174/SHA256SUMS` SHA-256
  `35e9bf4ad0e92fe74401d3bb30354972c853bd830503a5621bd09049ad42a4f1`).
- **Standalone `--fresh` kernel replay (`kernel-exact174`)**:
  `leanchecker -v --fresh Check` with `LEAN_ABORT_ON_PANIC=1` passed in
  `21:08.51` wall clock (`20:03:20`–`20:24:29+08:00`, exit 0,
  `replaying Check with --fresh`, max RSS `8,414,452` KB; `RECEIPT`
  SHA-256
  `0d3bc2fa561269b516da0a852996d74b98811665527e7dffbbc79b68b53fd93f`).
- **Full from-source build + `--fresh` kernel replay (`proof174 --fresh`)**:
  rebuilt all 125 modules from source with `LEAN_ABORT_ON_PANIC=1` and
  ran `leanchecker -v --fresh Check` in `25:57.76` wall clock
  (`19:57:22`–`20:23:19+08:00`, `--jobs 160`, exit 0, max RSS
  `8,413,632` KB; `proof174/SHA256SUMS` SHA-256
  `fab751d4a60513037dc47ce882f8e960fd512d461ed99ef2de8534fb954cfbb2`).
  Overall wall span from `19:57:22+08:00` to `20:24:29+08:00`: `27m07s`.
- **Object equivalence**: **125/125** closure `.olean` objects
  (including **13/13** local `.olean` objects) matched byte-for-byte
  between `exact174` and `proof174`:
  - `Check.olean`: `d25c7cce6118abbce16f16f0dcfa4c9c11993942276b3eb7d0967b9eec4b4662`
  - `TargetAuxiliaryPositive/AuxiliaryPositive.olean`: `83aa296900a18d592299c509ab7cdaa1b09ee4716a2445142264c95725742d24`
  - `TargetAuxiliaryPositive/CarExp.olean`: `df2ff8f52a3adb3488a2ea8928f6978e199c0e1c6c4b162fea3d94404828a33b`
  - `TargetAuxiliaryPositive/FlowGram.olean`: `93dcac0a197b89aeb150a8b82f6c7a4a6660dbf67ad9741e1556445e8084f68c`
  - `TargetAuxiliaryPositive/GrassmannDeriv.olean`: `ba571c7ae6f9d19bf4c80300354950bbbaff8ffe721ac75eaa677e500f6317c1`
  - `TargetAuxiliaryPositive/HaarGram.olean`: `3fdb8b3a64064c6de84586fafa06e0e1bf8c85945ddc5e27c877ad357f8d7315`
  - `TargetAuxiliaryPositive/HeatFlow.olean`: `defb877130f3b7e0136cdec2c38b4528d2f6d330f26bd12d662279577f03dede`
  - `TargetAuxiliaryPositive/HeatSplit.olean`: `53433416f0b975ec3dba230ec32590c93a7c828954acd0b1a24d0998181c4d6f`
  - `TargetAuxiliaryPositive/HeatSplitCore.olean`: `927c0dadbf3cd695127e9bdce8e5bfa200055ea9e8634ff26146d41b59245d25`
  - `TargetAuxiliaryPositive/IntegralPositivity.olean`: `1a1772f7762e709db8dd987cbe3408e556f5af90376bcafdf503c558e3e8b644`
  - `TargetAuxiliaryPositive/MassBerezinGram.olean`: `518af2a3d02cadb14355c430b40be54ba3950a5dad8da2694d587a666d6db422`
  - `TargetAuxiliaryPositive/SeamRetiming.olean`: `d2ba650d2337a4d7f94836592a925b96d449065b8ec5a071a5b332dc747960d2`
  - `TargetAuxiliaryPositive/SymmetriesSeam.olean`: `f0b90a24b9fa42ba79566523af3f264ca7ef3f0a198e9a7f75b84790fb2bcfc4`
