import TargetExactClauses.Step13Schedule
import TargetProductPeriods.OneDepth
import TargetReconstruction.Statements.OpenInputs

/-!
# Section 1 Choices for `#2395` `OpenInputs` (`ChoiceSchedule`)

Discharges the seven Section 1 choice clauses of `TargetReconstruction.OpenInputs`
(`cutoff`, `period`, `periods`, `cells`, `sites`, `coupling`, `blocks`) unconditionally
on `TargetExactClauses.Step13Schedule` + `TargetProductPeriods.centered_grid`, together
with `UniformOrder.Path` and `UniformOrder.CenteredRows` (and preservation under uniform
cutoff thinning `depths φ` for `StrictMono φ`).
-/

set_option autoImplicit false
noncomputable section

namespace TargetOpenBridge
open Filter Topology Set MeasureTheory Matrix Complex Paper
open TargetReconstruction TargetReconstruction.UniformOrder TargetExactClauses
open scoped BigOperators

/-! ## Parity-preserving renormalization projection -/

open Classical in
/-- Project any renormalization matrix onto its parity-preserving blocks.
Equals `Z` whenever `Z` already respects fermionic parity. -/
def parityBlock (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) :
    ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ :=
  fun m n l l' => if (l.fermionic ↔ l'.fermionic) then Z m n l l' else 0

theorem parityBlock_blocks (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) :
    ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → parityBlock Z m n l l' = 0 := by
  intro m n l l' h
  simp [parityBlock, h]

theorem parityBlock_eq_self {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (hZ : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) :
    parityBlock Z = Z := by
  funext m n l l'
  by_cases h : l.fermionic ↔ l'.fermionic
  · simp [parityBlock, h]
  · simp [parityBlock, h, hZ m n l l' h]

/-! ## Canonical `centered_grid` block size and cutoff -/

/-- Threshold block size `B₀` from `TargetProductPeriods.centered_grid`. -/
def canonicalBlockThreshold : ℕ :=
  centered_grid.choose

/-- Canonical admissible block size `B ≥ B₀` for `centered_grid`. -/
def canonicalBlockSize : ℕ+ :=
  ⟨max canonicalBlockThreshold 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩

private theorem canonicalBlockSize_ge : canonicalBlockThreshold ≤ (canonicalBlockSize : ℕ) :=
  le_max_left _ _

/-- Canonical `IsCutoff` function working simultaneously for all periods, mesh refinements,
couplings, and parity-preserving renormalizations on `tiledSize canonicalBlockSize M`. -/
def canonicalCutoff : SU2 → ℝ :=
  (centered_grid.choose_spec canonicalBlockSize canonicalBlockSize_ge).choose

theorem canonical_grid_spec
    (d : ℕ → ℝ) (M : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ)
    (hd : ∀ m, 0 < d m) (hdt : Tendsto d atTop atTop)
    (hM : ∀ m, Tendsto (fun n => (M m n : ℝ)) atTop atTop)
    (hβ : ∀ m, Tendsto (β m) atTop atTop)
    (hZ : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) :
    Path canonicalCutoff (tiledSize canonicalBlockSize M)
        (fixedSpacing d (tiledSize canonicalBlockSize M)) β Z ∧
      CenteredRows (tiledSize canonicalBlockSize M) canonicalCutoff ∧
      ∀ m n, (tiledSize canonicalBlockSize M m n : ℝ) *
        fixedSpacing d (tiledSize canonicalBlockSize M) m n = d m :=
  (centered_grid.choose_spec canonicalBlockSize canonicalBlockSize_ge).choose_spec
    d M β Z hd hdt hM hβ hZ

/-! ## Concrete Step 13(b) schedule on `canonicalCutoff` -/

/-- Triadic physical period schedule `p m = 2 * 3 ^ m`. -/
def step13Period : ℕ → ℝ := triadicPeriod 1

/-- Dyadic tiled lattice sizes `N m n = canonicalBlockSize * 2 ^ n`. -/
def step13Sites : ℕ → ℕ → ℕ+ := tiledSize canonicalBlockSize dyadicTiles

/-- Step 13(b) 1-loop asymptotically free coupling schedule `β m n = (12 / (4π)²) log(1/a)`. -/
def step13Beta : ℕ → ℕ → ℝ := step13Coupling step13Period step13Sites

private theorem pow3_pos (m : ℕ) : 0 < (3 : ℕ) ^ m :=
  pow_pos (by decide) m

private theorem pow3_tendsto : Tendsto (fun m : ℕ => ((3 ^ m : ℕ) : ℝ)) atTop atTop := by
  have h : Tendsto (fun m : ℕ => ((3 : ℝ) ^ m)) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  simpa using h

theorem step13Period_pos (m : ℕ) : 0 < step13Period m :=
  cellPeriod_pos one_pos pow3_pos m

theorem step13Period_tendsto : Tendsto step13Period atTop atTop :=
  cellPeriod_tendsto one_pos pow3_tendsto

theorem step13Period_cells :
    ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, step13Period m = 2 * (H : ℝ) * ℓ :=
  cellPeriod_cells one_pos (fun k => 3 ^ k)

theorem step13Sites_tendsto (m : ℕ) :
    Tendsto (fun n => (step13Sites m n : ℝ)) atTop atTop :=
  tiled_growth canonicalBlockSize tendsto_dyadicTiles m

theorem step13Beta_tendsto (m : ℕ) : Tendsto (step13Beta m) atTop atTop :=
  tendsto_step13Coupling step13Period_pos step13Sites_tendsto m

theorem step13_path (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ)
    (hZ : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) :
    Path canonicalCutoff step13Sites (fixedSpacing step13Period step13Sites) step13Beta Z :=
  (canonical_grid_spec step13Period dyadicTiles step13Beta Z
    step13Period_pos step13Period_tendsto tendsto_dyadicTiles step13Beta_tendsto hZ).1

theorem canonicalCutoff_isCutoff : IsCutoff canonicalCutoff :=
  (step13_path (fun _ _ => 1) identity_blocks).cutoff

theorem step13_centeredRows : CenteredRows step13Sites canonicalCutoff :=
  (canonical_grid_spec step13Period dyadicTiles step13Beta (fun _ _ => 1)
    step13Period_pos step13Period_tendsto tendsto_dyadicTiles step13Beta_tendsto identity_blocks).2.1

/-! ## Bundled Section 1 choice schedule for `OpenInputs` -/

/-- Complete Section 1 choice bundle aligned verbatim with `TargetReconstruction.OpenInputs`,
plus `UniformOrder.Path` and `UniformOrder.CenteredRows` for downstream chessboard bounds. -/
structure OpenChoiceSchedule where
  c : SU2 → ℝ
  p : ℕ → ℝ
  N : ℕ → ℕ → ℕ+
  β : ℕ → ℕ → ℝ
  Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ
  cutoff : IsCutoff c
  period : ∀ m, 0 < p m
  periods : Tendsto p atTop atTop
  cells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * (H : ℝ) * ℓ
  sites : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop
  coupling : ∀ m, Tendsto (β m) atTop atTop
  blocks : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0
  path : Path c N (fixedSpacing p N) β Z
  centered : CenteredRows N c

/-- Uniform cutoff thinning `n ↦ φ n` preserves every Section 1 choice clause, `Path`,
and `CenteredRows`, and satisfies `fixedSpacing p (depths φ N) = depths φ (fixedSpacing p N)`. -/
def OpenChoiceSchedule.thin (S : OpenChoiceSchedule) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    OpenChoiceSchedule where
  c := S.c
  p := S.p
  N := depths φ S.N
  β := depths φ S.β
  Z := depths φ S.Z
  cutoff := S.cutoff
  period := S.period
  periods := S.periods
  cells := S.cells
  sites m := (S.sites m).comp hφ.tendsto_atTop
  coupling m := (S.coupling m).comp hφ.tendsto_atTop
  blocks m n l l' h := S.blocks m (φ n) l l' h
  path := S.path.thin (φ := fun _ => φ) (fun _ => hφ)
  centered := S.centered.mono fun _ hm => hφ.tendsto_atTop.eventually hm

theorem depths_fixedSpacing (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (φ : ℕ → ℕ) :
    depths φ (fixedSpacing p N) = fixedSpacing p (depths φ N) :=
  rfl

/-- General `centered_grid` Section 1 choice schedule for arbitrary cell side `ℓ > 0`,
diverging cell counts `H`, mesh refinements `M`, coupling schedule `β`, and parity-preserving `Z`. -/
def centeredGridChoiceSchedule
    {ℓ : ℝ} (hℓ : 0 < ℓ) {H : ℕ → ℕ}
    (hHpos : ∀ m, 0 < H m) (hHtop : Tendsto (fun m => (H m : ℝ)) atTop atTop)
    (M : ℕ → ℕ → ℕ+) (hM : ∀ m, Tendsto (fun n => (M m n : ℝ)) atTop atTop)
    (β : ℕ → ℕ → ℝ) (hβ : ∀ m, Tendsto (β m) atTop atTop)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ)
    (hZ : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) :
    OpenChoiceSchedule :=
  let p := cellPeriod ℓ H
  let N := tiledSize canonicalBlockSize M
  have hspec := canonical_grid_spec p M β Z
    (cellPeriod_pos hℓ hHpos) (cellPeriod_tendsto hℓ hHtop) hM hβ hZ
  { c := canonicalCutoff
    p := p
    N := N
    β := β
    Z := Z
    cutoff := canonicalCutoff_isCutoff
    period := cellPeriod_pos hℓ hHpos
    periods := cellPeriod_tendsto hℓ hHtop
    cells := cellPeriod_cells hℓ H
    sites := tiled_growth canonicalBlockSize hM
    coupling := hβ
    blocks := hZ
    path := hspec.1
    centered := hspec.2.1 }

/-- Step 13(b) Section 1 choice schedule discharging `cutoff`, `period`, `periods`, `cells`,
`sites`, `coupling`, `Path`, and `CenteredRows` for any `ℓ > 0`, diverging `H`, and
parity-preserving `Z`. -/
def step13ChoiceSchedule
    {ℓ : ℝ} (hℓ : 0 < ℓ) {H : ℕ → ℕ}
    (hHpos : ∀ m, 0 < H m) (hHtop : Tendsto (fun m => (H m : ℝ)) atTop atTop)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ)
    (hZ : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) :
    OpenChoiceSchedule :=
  centeredGridChoiceSchedule hℓ hHpos hHtop dyadicTiles tendsto_dyadicTiles
    (step13Coupling (cellPeriod ℓ H) (tiledSize canonicalBlockSize dyadicTiles))
    (tendsto_step13Coupling (cellPeriod_pos hℓ hHpos)
      (tiled_growth canonicalBlockSize tendsto_dyadicTiles))
    Z hZ

/-- Unconditional Step 13(b) choice schedule for any unconstrained matrix family `Z₀` via
`parityBlock Z₀`: discharges ALL seven Section 1 choice clauses of `OpenInputs` with zero
hypotheses. -/
def defaultStep13Schedule (Z₀ : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) :
    OpenChoiceSchedule :=
  step13ChoiceSchedule one_pos pow3_pos pow3_tendsto (parityBlock Z₀) (parityBlock_blocks Z₀)

/-- Completely concrete unconditional Section 1 choice witness (`Z = 1`) discharging all seven
choice clauses of `OpenInputs` together with `Path` and `CenteredRows`. -/
theorem step13_concrete_open_choices : Nonempty OpenChoiceSchedule :=
  ⟨step13ChoiceSchedule one_pos pow3_pos pow3_tendsto (fun _ _ => 1) identity_blocks⟩

end TargetOpenBridge
