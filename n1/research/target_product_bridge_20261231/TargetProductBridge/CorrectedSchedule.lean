import TargetProductPeriods.CenterGrid
import TargetProductPeriods.OneDepth
import TargetReconstruction.Statements.ProductInputs

/-!
# Arbitrary Step 13 Schedules & Corrected `β = 4/g²` Coupling (`CorrectedSchedule`)

Directly addresses Point 1 of the `#2465` review:

1. **Primary parameterized arbitrary-schedule theorem (`arbitrary_centered_schedule`)**:
   Accepts **any** cell side `ℓ > 0`, diverging positive cell counts `H`, mesh refinements `M`,
   **any** diverging Step 13 bare coupling sequence `β : ℕ → ℕ → ℝ` (`∀ m, Tendsto (β m) atTop atTop`,
   including 1-loop, 2-loop `log log` terms, and complex-continued fitted schedules `(P.b _ _ δ).re`
   from `#2431`/`#2474`), and any parity-preserving renormalization matrix family `Z` (or `parityBlock Z₀`).
   Discharges every schedule choice clause (`cutoff`, `period`, `periods`, `cells`, `sites`, `coupling`,
   `blocks`, `even`) together with `UniformOrder.Path`, `UniformOrder.CenteredRows`, and exact fixed
   period `N * a = d`, and preserves all clauses under arbitrary period/cutoff subsequences `(ψ, φ)`.

2. **4× coupling fix (`correctedStep13Coupling`) — kept strictly as a choice-existence example**:
   In `Paper.Target.wilsonWeight`, the Wilson weight is `exp (β / 2 * tr U_p)` with `β = 4 / g²`.
   For 4D `N = 1` `SU(2)` SYM (`b₀ = 3 C₂(SU(2)) = 6`), `1 / g² ~ (12 / (4π)²) log(1/a) = (3 / (4π²)) log(1/a)`,
   so `β = 4 / g² ~ 4 * (12 / (4π)²) log(1/a) = (3 / π²) log(1/a)`.
   `Step13Schedule.lean` (`#2402`/`#2465`) previously used `12 / (4π)² = 3 / (4π²)` (missing the factor `4`).
   We define `correctedStep13Coupling := (3 / Real.pi ^ 2) * Real.log (fixedSpacing d N m n)⁻¹`,
   verify `four_mul_invGsq_coeff : 4 * (12 / (4 * Real.pi) ^ 2) = 3 / Real.pi ^ 2`, also provide a
   2-loop `log log` example (`twoLoopStep13Coupling`), and keep concrete schedules strictly as
   choice-existence witnesses (`correctedStep13_choice_example`).
-/

set_option autoImplicit false
noncomputable section

namespace TargetProductBridge
open Filter Topology Set MeasureTheory Matrix Complex Paper
open TargetReconstruction TargetReconstruction.UniformOrder
open scoped BigOperators

/-! ## 1. Parity-preserving renormalization projection -/

open Classical in
/-- Project any renormalization matrix family onto its parity-preserving blocks. -/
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

theorem identity_blocks :
    ∀ (_m _n : ℕ) (l l' : Paper.Field),
      ¬ (l.fermionic ↔ l'.fermionic) →
      (1 : Matrix Paper.Field Paper.Field ℂ) l l' = 0 := by
  intro _ _ l l' h
  have hne : l ≠ l' := fun heq => h (heq ▸ Iff.rfl)
  simp [hne]

/-! ## 2. Canonical `centered_grid` cutoff and lattice grid helpers -/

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

/-- `tiledSize B M m n = M m n * 2 * B` is always even, matching `#2474`'s `even` clause. -/
theorem tiledSize_even (B : ℕ+) (M : ℕ → ℕ → ℕ+) (m n : ℕ) :
    Even (tiledSize B M m n).val := by
  refine ⟨(M m n).val * B.val, ?_⟩
  simp only [tiledSize, PNat.mul_coe]
  change (M m n).val * 2 * B.val = (M m n).val * B.val + (M m n).val * B.val
  ring

/-- Physical periods cut into `2 * H m` cells of fixed side `ℓ`. -/
def cellPeriod (ℓ : ℝ) (H : ℕ → ℕ) (m : ℕ) : ℝ := 2 * (H m : ℝ) * ℓ

theorem cellPeriod_pos {ℓ : ℝ} (hℓ : 0 < ℓ) {H : ℕ → ℕ} (hH : ∀ m, 0 < H m) (m : ℕ) :
    0 < cellPeriod ℓ H m := by
  have hm : (0 : ℝ) < (H m : ℝ) := by exact_mod_cast hH m
  unfold cellPeriod
  positivity

theorem cellPeriod_tendsto {ℓ : ℝ} (hℓ : 0 < ℓ) {H : ℕ → ℕ}
    (hH : Tendsto (fun m => (H m : ℝ)) atTop atTop) :
    Tendsto (cellPeriod ℓ H) atTop atTop := by
  have h2ℓ : 0 < 2 * ℓ := by positivity
  have hEq : cellPeriod ℓ H = fun m => (2 * ℓ) * (H m : ℝ) := by
    funext m; unfold cellPeriod; ring
  rw [hEq]
  exact Tendsto.const_mul_atTop h2ℓ hH

theorem cellPeriod_cells {ℓ : ℝ} (hℓ : 0 < ℓ) (H : ℕ → ℕ) :
    ∃ ℓ₀ > 0, ∀ᶠ i in atTop, ∃ k : ℕ, cellPeriod ℓ H i = 2 * (k : ℝ) * ℓ₀ :=
  ⟨ℓ, hℓ, Eventually.of_forall fun i => ⟨H i, rfl⟩⟩

/-! ## 3. PRIMARY arbitrary-schedule bundle and theorem -/

/-- Complete schedule bundle accepting **any** fitted Step 13 coupling sequence `β`
(1-loop, 2-loop `log log`, or complex-continued fitted `Re(P.b _ _ δ)` from `#2431`/`#2474`),
with all choice clauses (`cutoff`, `period`, `periods`, `cells`, `sites`, `coupling`, `blocks`,
`even`), `UniformOrder.Path`, and `UniformOrder.CenteredRows`. -/
structure ArbitrarySchedule where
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
  even : ∀ m, ∀ᶠ n in atTop, Even (N m n).val
  path : Path c N (fixedSpacing p N) β Z
  centered : CenteredRows N c

/-- An `ArbitrarySchedule` passes cleanly to arbitrary period (`ψ`) and cutoff (`φ`) subsequences,
matching `#2431`/`#2474`'s `(v, t)` thinning. -/
def ArbitrarySchedule.thin (S : ArbitrarySchedule) {ψ φ : ℕ → ℕ}
    (hψ : StrictMono ψ) (hφ : StrictMono φ) : ArbitrarySchedule where
  c := S.c
  p m := S.p (ψ m)
  N m n := S.N (ψ m) (φ n)
  β m n := S.β (ψ m) (φ n)
  Z m n := S.Z (ψ m) (φ n)
  cutoff := S.cutoff
  period m := S.period (ψ m)
  periods := S.periods.comp hψ.tendsto_atTop
  cells := S.cells.imp fun _ h => ⟨h.1, hψ.tendsto_atTop.eventually h.2⟩
  sites m := (S.sites (ψ m)).comp hφ.tendsto_atTop
  coupling m := (S.coupling (ψ m)).comp hφ.tendsto_atTop
  blocks m n := S.blocks (ψ m) (φ n)
  even m := hφ.tendsto_atTop.eventually (S.even (ψ m))
  path := fixed_path S.cutoff (fun m => S.period (ψ m)) (S.periods.comp hψ.tendsto_atTop)
    (fun m => (S.sites (ψ m)).comp hφ.tendsto_atTop)
    (fun m => (S.coupling (ψ m)).comp hφ.tendsto_atTop)
    (fun m n => S.blocks (ψ m) (φ n))
  centered := (hψ.tendsto_atTop.eventually S.centered).mono fun _ hm =>
    hφ.tendsto_atTop.eventually hm

/-- **PRIMARY parameterized arbitrary-schedule constructor**:
For ANY cell side `ℓ > 0`, diverging positive cell counts `H`, diverging mesh refinements `M`,
ANY diverging Step 13 bare coupling sequence `β` (including 1-loop, 2-loop `log log`, and
fitted complex-continued schedules), and any parity-preserving `Z`, constructs a full
`ArbitrarySchedule` on `canonicalCutoff` and `tiledSize canonicalBlockSize M`. -/
def arbitrary_centered_schedule
    {ℓ : ℝ} (hℓ : 0 < ℓ) {H : ℕ → ℕ}
    (hHpos : ∀ m, 0 < H m) (hHtop : Tendsto (fun m => (H m : ℝ)) atTop atTop)
    (M : ℕ → ℕ → ℕ+) (hM : ∀ m, Tendsto (fun n => (M m n : ℝ)) atTop atTop)
    (β : ℕ → ℕ → ℝ) (hβ : ∀ m, Tendsto (β m) atTop atTop)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ)
    (hZ : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) :
    ArbitrarySchedule :=
  let p := cellPeriod ℓ H
  let N := tiledSize canonicalBlockSize M
  have hspec := canonical_grid_spec p M β Z
    (cellPeriod_pos hℓ hHpos) (cellPeriod_tendsto hℓ hHtop) hM hβ hZ
  { c := canonicalCutoff
    p := p
    N := N
    β := β
    Z := Z
    cutoff := hspec.1.cutoff
    period := cellPeriod_pos hℓ hHpos
    periods := cellPeriod_tendsto hℓ hHtop
    cells := cellPeriod_cells hℓ H
    sites := tiled_growth canonicalBlockSize hM
    coupling := hβ
    blocks := hZ
    even := fun m => Eventually.of_forall fun n => tiledSize_even canonicalBlockSize M m n
    path := hspec.1
    centered := hspec.2.1 }

theorem canonicalCutoff_isCutoff : IsCutoff canonicalCutoff :=
  (canonical_grid_spec (fun m => (m : ℝ) + 1) (fun _ n => ⟨n + 1, Nat.succ_pos n⟩)
    (fun _ n => (n : ℝ)) (fun _ _ => 1)
    (fun m => by positivity)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    (fun _ => by
      simpa using (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    (fun _ => tendsto_natCast_atTop_atTop)
    identity_blocks).1.cutoff

theorem arbitrary_centered_schedule_length
    {ℓ : ℝ} (hℓ : 0 < ℓ) {H : ℕ → ℕ}
    (hHpos : ∀ m, 0 < H m) (hHtop : Tendsto (fun m => (H m : ℝ)) atTop atTop)
    (M : ℕ → ℕ → ℕ+) (hM : ∀ m, Tendsto (fun n => (M m n : ℝ)) atTop atTop)
    (β : ℕ → ℕ → ℝ) (hβ : ∀ m, Tendsto (β m) atTop atTop)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ)
    (hZ : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0)
    (m n : ℕ) :
    let S := arbitrary_centered_schedule hℓ hHpos hHtop M hM β hβ Z hZ
    (S.N m n : ℝ) * fixedSpacing S.p S.N m n = S.p m :=
  (canonical_grid_spec (cellPeriod ℓ H) M β Z
    (cellPeriod_pos hℓ hHpos) (cellPeriod_tendsto hℓ hHtop) hM hβ hZ).2.2 m n

/-! ## 4. Corrected 1-loop & 2-loop Step 13 couplings (choice-existence examples only) -/

/-- Dyadic tiling refinement `M m n = 2 ^ n` along each fixed-period row. -/
def dyadicTiles (_m n : ℕ) : ℕ+ := ⟨2 ^ n, pow_pos (by decide) n⟩

/-- Triadic period sequence `d m = 2 * 3^m * ℓ`. -/
def triadicPeriod (ℓ : ℝ) (m : ℕ) : ℝ := cellPeriod ℓ (fun k => 3 ^ k) m

theorem tendsto_dyadicTiles (m : ℕ) :
    Tendsto (fun n => (dyadicTiles m n : ℝ)) atTop atTop := by
  have h : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  simpa [dyadicTiles] using h

private theorem pow3_pos (m : ℕ) : 0 < (3 : ℕ) ^ m :=
  pow_pos (by decide) m

private theorem pow3_tendsto : Tendsto (fun m : ℕ => ((3 ^ m : ℕ) : ℝ)) atTop atTop := by
  have h : Tendsto (fun m : ℕ => ((3 : ℝ) ^ m)) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  simpa using h

/-- **Corrected** 1-loop asymptotically free `SU(2)` `N = 1` SYM Wilson coupling
`β = 4 / g² ~ (3 / π²) log(1 / a)` (matching `Paper.Target.wilsonWeight` and Step 12). -/
def correctedStep13Coupling (d : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (m n : ℕ) : ℝ :=
  (3 / Real.pi ^ 2) * Real.log (fixedSpacing d N m n)⁻¹

/-- Exact verification of the 4× factor between `β = 4 / g²` and `1 / g²`:
`4 * (12 / (4π)²) = 3 / π²`. -/
theorem four_mul_invGsq_coeff :
    (4 : ℝ) * (12 / (4 * Real.pi) ^ 2) = 3 / Real.pi ^ 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- `correctedStep13Coupling` is exactly `4` times the `1 / g²` expression
`(12 / (4π)²) log(1 / a)` that appeared in `#2402`/`#2465`. -/
theorem correctedStep13Coupling_eq_four_mul_invGsq
    (d : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (m n : ℕ) :
    correctedStep13Coupling d N m n =
      4 * ((12 / (4 * Real.pi) ^ 2) * Real.log (fixedSpacing d N m n)⁻¹) := by
  unfold correctedStep13Coupling
  rw [← four_mul_invGsq_coeff]
  ring

theorem tendsto_inv_fixedSpacing {d : ℕ → ℝ} {N : ℕ → ℕ → ℕ+}
    (hd : ∀ m, 0 < d m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop) (m : ℕ) :
    Tendsto (fun n => (fixedSpacing d N m n)⁻¹) atTop atTop := by
  have hEq : (fun n => (fixedSpacing d N m n)⁻¹) = fun n => (d m)⁻¹ * (N m n : ℝ) := by
    funext n
    simp only [fixedSpacing, inv_div]
    ring
  rw [hEq]
  exact Tendsto.const_mul_atTop (inv_pos.mpr (hd m)) (hN m)

theorem tendsto_correctedStep13Coupling {d : ℕ → ℝ} {N : ℕ → ℕ → ℕ+}
    (hd : ∀ m, 0 < d m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop) (m : ℕ) :
    Tendsto (correctedStep13Coupling d N m) atTop atTop := by
  have hc : 0 < (3 : ℝ) / Real.pi ^ 2 := by positivity
  exact Tendsto.const_mul_atTop hc (Real.tendsto_log_atTop.comp (tendsto_inv_fixedSpacing hd hN m))

/-- 2-loop asymptotically free coupling example with an arbitrary `c₂ * log(log(1/a))` term
(e.g. `c₂ = -(4 b₁ / b₀²) = -2 / π²` for 4D `N = 1` `SU(2)` SYM). -/
def twoLoopStep13Coupling (c₂ : ℝ) (d : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (m n : ℕ) : ℝ :=
  correctedStep13Coupling d N m n + c₂ * Real.log (Real.log (fixedSpacing d N m n)⁻¹)

theorem tendsto_twoLoopStep13Coupling (c₂ : ℝ) {d : ℕ → ℝ} {N : ℕ → ℕ → ℕ+}
    (hd : ∀ m, 0 < d m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop) (m : ℕ) :
    Tendsto (twoLoopStep13Coupling c₂ d N m) atTop atTop := by
  let y : ℕ → ℝ := fun n => Real.log (fixedSpacing d N m n)⁻¹
  have hy : Tendsto y atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_inv_fixedSpacing hd hN m)
  let c₁ : ℝ := 3 / Real.pi ^ 2
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  let ε : ℝ := (c₁ / 2) / (|c₂| + 1)
  have hε : 0 < ε := by positivity
  have hshift : Tendsto (fun n => (c₁ / 2) * y n - (|c₂| + 1) * (1 + |Real.log ε|)) atTop atTop :=
    (Tendsto.const_mul_atTop (half_pos hc₁) hy).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hshift
  filter_upwards [hy.eventually_ge_atTop 1] with n hyn
  have hy_pos : 0 < y n := lt_of_lt_of_le one_pos hyn
  have hlogy_nonneg : 0 ≤ Real.log (y n) := Real.log_nonneg hyn
  have hmul : Real.log (ε * y n) = Real.log ε + Real.log (y n) :=
    Real.log_mul hε.ne' hy_pos.ne'
  have hle : Real.log (ε * y n) ≤ ε * y n - 1 :=
    Real.log_le_sub_one_of_pos (mul_pos hε hy_pos)
  have hlogy_le : Real.log (y n) ≤ ε * y n + (1 + |Real.log ε|) := by
    have h1 : -Real.log ε ≤ |Real.log ε| := neg_le_abs _
    linarith
  have hc₂_le : -(c₂ * Real.log (y n)) ≤ (|c₂| + 1) * Real.log (y n) := by
    have h1 : -c₂ ≤ |c₂| := neg_le_abs c₂
    nlinarith
  have hprod : (|c₂| + 1) * (ε * y n) = (c₁ / 2) * y n := by
    dsimp [ε]
    have hne : |c₂| + 1 ≠ 0 := by positivity
    field_simp [hne]
  have hbound : (|c₂| + 1) * Real.log (y n) ≤ (c₁ / 2) * y n + (|c₂| + 1) * (1 + |Real.log ε|) := by
    have hnonneg : (0 : ℝ) ≤ |c₂| + 1 := by positivity
    nlinarith
  change (c₁ / 2) * y n - (|c₂| + 1) * (1 + |Real.log ε|) ≤ c₁ * y n + c₂ * Real.log (y n)
  linarith

/-- Concrete choice-existence example using the corrected 1-loop `β = (3 / π²) log(1/a)`. -/
def correctedStep13Schedule (Z₀ : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) :
    ArbitrarySchedule :=
  arbitrary_centered_schedule one_pos pow3_pos pow3_tendsto dyadicTiles tendsto_dyadicTiles
    (correctedStep13Coupling (triadicPeriod 1) (tiledSize canonicalBlockSize dyadicTiles))
    (tendsto_correctedStep13Coupling (cellPeriod_pos one_pos pow3_pos)
      (tiled_growth canonicalBlockSize tendsto_dyadicTiles))
    (parityBlock Z₀) (parityBlock_blocks Z₀)

/-- Concrete choice-existence example using a 2-loop `log log` coupling schedule. -/
def twoLoopStep13Schedule (c₂ : ℝ) (Z₀ : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) :
    ArbitrarySchedule :=
  arbitrary_centered_schedule one_pos pow3_pos pow3_tendsto dyadicTiles tendsto_dyadicTiles
    (twoLoopStep13Coupling c₂ (triadicPeriod 1) (tiledSize canonicalBlockSize dyadicTiles))
    (tendsto_twoLoopStep13Coupling c₂ (cellPeriod_pos one_pos pow3_pos)
      (tiled_growth canonicalBlockSize tendsto_dyadicTiles))
    (parityBlock Z₀) (parityBlock_blocks Z₀)

/-- Unconditional choice-existence witness discharging `cutoff`, `period`, `periods`, `cells`,
`sites`, `coupling`, `blocks`, `even`, `Path`, and `CenteredRows`. -/
theorem correctedStep13_choice_example : Nonempty ArbitrarySchedule :=
  ⟨correctedStep13Schedule (fun _ _ => 1)⟩

end TargetProductBridge
