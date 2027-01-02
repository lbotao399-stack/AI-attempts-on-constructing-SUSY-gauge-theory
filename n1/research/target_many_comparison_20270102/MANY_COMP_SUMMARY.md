# Wave 185 (`ManyComparison185`): Closed Lean 4.32 Reductions for Rows 10, 11, 12

- **Node**: `pro5kvrdma4` (`VM-16-7-ubuntu`, 384 vCPU, load ~11.0, ~985 GiB RAM free, `/data` 3.0T free)
- **Toolchain**: Lean `4.32.0` (`8c9756b28d64dab099da31a4c09229a9e6a2ef35`), `CUDA_VISIBLE_DEVICES=""`, `nice -n 10`, `--jobs 160` max, `--trust=0`, `-DwarningAsError=true` on all own modules, `LEAN_ABORT_ON_PANIC=1`
- **Upstream `origin/main` SHA**: `3bb2a6dbb24a135afebacba0242efada119c80d9`
- **Remote workdir**: `/data/guoshaoyang/susy-lean-verify-xu21-20261228-0151/target150/work185_manycomp/`
- **Local synced dir**: `/Users/guoshaoyang/Desktop/workdir/Ideas/susy-dot-verifications/remote-runs/astra-side-1229-2203/priority/target150/src185/`
- **Prebuilt `.olean` baseline**: `1183` from `exact183` (SHA-256 matched against `origin/main` for `TargetBareTransport/*`, `TargetLabelMotion/{Slot,Smearing}`, `TargetReconstruction/Statements/{ComparedWords,OneInputs}`, `TargetSourceMoments/*`) + `32` missing `.olean`s from `exact178` (`TargetAuxiliaryPositive/*`, `TargetReconstruction/Auxiliary/*`, etc.) — `Paper.TargetTests` present (`True`)
- **Staged + own modules compiled**: 42/42 (`38` staged upstream from `origin/main` + `4` own modules in `TargetManyComparison` / `Check185`), wall `28.2s`, `fail=0`
- **Total `.olean`s in build**: `1257` (`1183` from `exact183` + `32` from `exact178` + `42` local); **`Check185` transitive project closure**: `1247` modules
- **Forbidden-token scan** (`sorry`, `admit`, `axiom`, `unsafe`, `opaque`, `partial`, `native_decide`, comment-stripped): `0` hits
- **`#print axioms` audit (`Check185`)**: `34/34` exported theorems strictly within `{propext, Classical.choice, Quot.sound}` (`NON_STANDARD=0`)
- **`leanchecker -v --fresh Check185`**: **exit code `0`**, wall `1326.66s` (`22:06.65`), user `1322.78s`, sys `3.81s`, CPU `99%`, peak RSS `8912732 KiB` (`~8.50 GiB`)

## Byte-Identical SHA-256 (Local ↔ Remote)

| File | SHA-256 |
|---|---|
| `TargetManyComparison/ManyFromChessboard.lean` | `c714217b75e26d19dde00ea87854ce582afa2dae008fb26f64feae9ec38510b4` |
| `TargetManyComparison/WordComparisonFromBlocks.lean` | `41322701da311badfc1e99cdcc568996213d937c2084293a97358acc58efd6fe` |
| `TargetManyComparison/ProbesFromDefects.lean` | `89fd2ae0a60ec75418c37fff82ea309e2b7e1409b8e3e6ed72c28c364e557b99` |
| `Check185.lean` | `4f7aae535fe3237ee1aef3ed45d2c65f9a8088b2b62aea6ebd1e39bbcbc13b9` |

## Scope & Exact Upstream Targets

Zero overlap with `[SUSY]`'s 2027-01-02 files (`target_bare_differences`, `target_bare_seeds`, `target_contact_jets`, `target_enclosing_test`, `target_generation_*`, `target_graded_clusters`, `target_plane_jets`, `target_stress_transfer`, `target_thin_*`, `target_ward_exponential`).
No rotations, forward cone, `LimitData`, or single-field factorization `D(FG) = D(F) D(G)` are assumed.

| Row | Upstream target (`origin/main`) | Module | Exported theorems |
|---|---|---|---|
| **12 (`many`)** | `TargetBareTransport.many`, `OneArray.many`, `RawArray.Laws.many` | `TargetManyComparison/ManyFromChessboard.lean` | `many_of_split_const`, `many_of_chessboard_bound`, `many_of_single_seminorm_chessboard`, `many_of_cell_realizations`, `many_of_bareLimit_chessboard`, `many_of_bareLimit_realizations`, `bell_le_factorial`, `bell_many_of_sourceRecursion_weighted`, `many_of_sourceRecursion_factorial_weighted`, `many_of_sourceRecursion_compensated`, `sourceRecursion_fixed_length_bound`, `many_and_bounded_of_bare`, `oneArray_many_of_bareLimit_chessboard`, `oneArray_many_of_bareLimit_realizations` |
| **11 (`comparison`)** | `TargetReconstruction.RawArray.WordComparison` (`#2589`) + `reflectionFromWords` + `AuxiliaryPositive` | `TargetManyComparison/WordComparisonFromBlocks.lean` | `normalized_diff_le_of_lower_bound`, `auxParams_of_centered_mass`, `wordComparison_of_blocks`, `wordComparison_of_rate_blocks`, `wordComparison_of_partition_blocks`, `wordComparison_of_exists_mirror_blocks`, `reflection_of_wordComparisonBlocks`, `reflection_of_rate_blocks`, `reflection_of_partition_blocks` |
| **10 (`probes`)** | `TargetBareTransport.probes` (26 forward-face probes) | `TargetManyComparison/ProbesFromDefects.lean` | `card_probes_eq_26`, `separate_drop_slot`, `probe_slot_split`, `probes_of_defect_and_bareBound`, `probes_of_nonneg_defect_and_bareBound`, `probes_of_bare_face_defect`, `probes_of_bare_face_limit`, `probes_of_uniform_face_defect_bound`, `probes_of_sourceRecursion_and_defect`, `probes_of_subseq_face_defect`, `marked_and_null_and_bounded_of_probes` |

## What Is Proved (Closed Reductions) vs What Remains Open

### Row 12 (`many`)
- **Proved**:
  - Separate-constant glue (`C = max C₀ C₁`) and upgrade from single `SchwartzMap.seminorm ℂ 0 j` to `(Finset.range (j+1)).sup (SchwartzMap.seminorm ℂ 0)`.
  - Exact `TargetBareTransport.many` from per-insertion chessboard bounds and directly from `TargetReconstruction.Cells.Realization` witnesses (`Realization.bound`), both directly on `T` and passed through `TargetBareTransport.bareLimit`.
  - Exact combinatorial theorem `bell_le_factorial : ∀ n, bell n ≤ n.factorial` (via injective encoding of partitions of `Fin (n+1)` into `Σ S : Finset (Fin n), Finpartition S` + `TargetSourceMoments.card_finpartition_eq_bell`).
  - Direct call `sourceRecursion_fixed_length_bound` invoking `TargetSourceMoments.fullMoment_bound_sourceRecursion_weighted` at fixed word length `k` and schedule `A`.
  - Honest `bell_many_of_sourceRecursion_weighted` (exposing `(bell w.length : ℝ)` explicitly without hiding it), `many_of_sourceRecursion_factorial_weighted` (exact `many` under explicit `1 / w.length.factorial` normalization), and `many_of_sourceRecursion_compensated` (exact `many` under explicit geometric-in-length moment bound).
  - Exact bridges `many_and_bounded_of_bare`, `oneArray_many_of_bareLimit_chessboard`, `oneArray_many_of_bareLimit_realizations` into the exact `OneArray.many` field type (plus `RawArray.Bounded` and `NullReference`).
- **Open physical estimates**:
  - Constructing uniform-in-`(m, n, ε, w)` chessboard / `TargetReconstruction.Cells.Realization` witnesses (with `C₀, C, E, B₀, K, j` independent of `m, n, ε, w`) for finite-cutoff `bareValue`, including the nonlocal overlap action / two-vector reflection positivity gap (`ActualTwoVectorRP` in `target_actual_board_20261231`).
  - For the `TargetSourceMoments` route: constructing uniform block-step maps `X` satisfying `X.Bounded A N_n`, and controlling the `bell w.length` partition sum (for unconstrained word length `k ≲ (p m / ε)^4`, `bell k ~ (k / log k)^k` contains a `(p m / ε)^4 log(p m)` term not bounded by `exp(C * p m ^ 4) * (C / ε ^ K)^k`).

### Row 11 (`comparison`, `#2589`)
- **Proved**:
  - `normalized_diff_le_of_lower_bound`: `‖N₁ / Z₁ - N₂ / Z₂‖ ≤ (η₁ + η₂ * K) / δ` isolating the bounded-deficit physical partition function lower bound `δ ≤ ‖Z₁‖`.
  - `auxParams_of_centered_mass`: `0 ≤ s → 0 ≤ 2 * s` and `|m| < 1 → 1 - m ≠ 0` (`u = 2s`, `M = m / (1 - m)`).
  - Three explicit non-circular decompositions of `RawArray.WordComparison`:
    - `WordComparisonBlocks` (five `ε / 3` / `InPast` / `0 ≤ u` blocks),
    - `WordComparisonRateBlocks` (fixed-`t` cutoff convergence `n → ∞` + vanishing depth rates `r₁, r₃ → 0`),
    - `WordComparisonPartitionBlocks` (explicitly isolating `δ ≤ ‖Z_phys‖`, `‖Z_phys - Z_aux‖ ≤ η`, `‖N_phys - N_aux‖ ≤ η`),
    plus single-mirror convenience `wordComparison_of_exists_mirror_blocks` via `IsMirror.unique`.
  - End-to-end composition with `TargetReconstruction.reflectionFromWords` and already-proved `TargetAuxiliaryPositive.auxiliaryPositive_proved` (`reflection_of_wordComparisonBlocks`, `reflection_of_rate_blocks`, `reflection_of_partition_blocks`).
- **Open physical estimates**:
  - Constructing the actual averaged whole-word observables `W t n w` (draws integrated, contact constant included, lying in `InPast` for large `t` and eventually all `n`).
  - Proving the literal-to-depth-`t` physical word difference bound, the auxiliary flow start/fit and normalized integral difference bound (including bounded-deficit `Z_phys ≥ δ > 0`), and the plane-shift (`-a/2 → 0`) / reflected plaquette / `mix`-adjoint commutation bound.

### Row 10 (`probes`)
- **Proved**:
  - `card_probes_eq_26` confirming `Fintype.card TargetLabelMotion.Index = 26`.
  - `separate_drop_slot` and exact finite-cutoff linearity identity `probe_slot_split` (via `TargetBareTransport.physical_row`).
  - Non-circular reductions `probes_of_defect_and_bareBound`, `probes_of_nonneg_defect_and_bareBound`, `probes_of_bare_face_defect`, `probes_of_bare_face_limit`, `probes_of_uniform_face_defect_bound`, `probes_of_sourceRecursion_and_defect` (wired to `TargetSourceMoments.bareBound_of_recursion`), and `probes_of_subseq_face_defect` (via `TargetBareTransport.full_test`).
  - Downstream composition `marked_and_null_and_bounded_of_probes` yielding `marked`, `NullReference`, and `RawArray.Bounded` for `ref.comp faces`.
- **Open physical estimates**:
  - Proving that the 26 finite-cutoff single-insertion forward-face defect norms `(unit l, -g n)` vanish relative to spectator words as `n → ∞`, that spectator replacement on `(0, g n - ref (faces (unit l)))` vanishes, and that the pure-bare face-minus-reference `bareValue` vanishes along the cutoff limit.
