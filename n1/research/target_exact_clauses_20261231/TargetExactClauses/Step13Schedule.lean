import TargetProductPeriods.CenterGrid
import TargetReconstruction.Statements.Root

/-!
# Step 13(b) parameter schedule and countable label span

Constructs concrete lattice parameter schedules `(B, c, d, M, N, a, β, Z)` that are
simultaneously compatible with `TargetProductPeriods.centered_grid` and discharge every
choice clause of `LatticeLimit` (`cutoff`, `positive`, `spacing`, `coupling`, `period`,
`blocks`) and `PeriodicLaws` (`periods`, `cells`), together with `AverageInputs.countable`
for finite-dimensional, countably-generated, and graded finite-dimensional label spaces
(including `Paper.Field → ℂ`).
-/

namespace TargetExactClauses
open Filter Topology Set MeasureTheory Matrix Complex Paper
open TargetReconstruction TargetReconstruction.UniformOrder
open scoped BigOperators
noncomputable section

/-! ## Concrete Step 13(b) parameter sequences -/

/-- Dyadic tiling refinement `M m n = 2 ^ n` along each fixed-period row. -/
def dyadicTiles (_m n : ℕ) : ℕ+ := ⟨2 ^ n, pow_pos (by decide) n⟩

/-- Physical periods cut into `2 * H m` cells of fixed side `ℓ`. -/
def cellPeriod (ℓ : ℝ) (H : ℕ → ℕ) (m : ℕ) : ℝ := 2 * (H m : ℝ) * ℓ

/-- Triadic period sequence `d m = 2 * 3^m * ℓ` matching Limits §3. -/
def triadicPeriod (ℓ : ℝ) (m : ℕ) : ℝ := cellPeriod ℓ (fun k => 3 ^ k) m

/-- Asymptotically free 1-loop SU(2) N=1 SYM coupling schedule `β = (12 / (4π)²) log(1/a)`. -/
def step13Coupling (d : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (m n : ℕ) : ℝ :=
  (12 / (4 * Real.pi) ^ 2) * Real.log (fixedSpacing d N m n)⁻¹

theorem tendsto_dyadicTiles (m : ℕ) :
    Tendsto (fun n => (dyadicTiles m n : ℝ)) atTop atTop := by
  have h : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  simpa [dyadicTiles] using h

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

theorem tendsto_step13Coupling {d : ℕ → ℝ} {N : ℕ → ℕ → ℕ+}
    (hd : ∀ m, 0 < d m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop) (m : ℕ) :
    Tendsto (step13Coupling d N m) atTop atTop := by
  have hc : 0 < (12 : ℝ) / (4 * Real.pi) ^ 2 := by positivity
  have hinv : Tendsto (fun n => (fixedSpacing d N m n)⁻¹) atTop atTop := by
    have hEq : (fun n => (fixedSpacing d N m n)⁻¹) = fun n => (d m)⁻¹ * (N m n : ℝ) := by
      funext n
      simp only [fixedSpacing, inv_div]
      ring
    rw [hEq]
    exact Tendsto.const_mul_atTop (inv_pos.mpr (hd m)) (hN m)
  exact Tendsto.const_mul_atTop hc (Real.tendsto_log_atTop.comp hinv)

theorem identity_blocks :
    ∀ (_m _n : ℕ) (l l' : Paper.Field),
      ¬ (l.fermionic ↔ l'.fermionic) →
      (1 : Matrix Paper.Field Paper.Field ℂ) l l' = 0 := by
  intro _ _ l l' h
  have hne : l ≠ l' := fun heq => h (heq ▸ Iff.rfl)
  simp [hne]

/-! ## Main Step 13(b) schedule compatible with `TargetProductPeriods.centered_grid` -/

/-- For any cell side `ℓ > 0` and diverging positive cell counts `H m`, there exist an
admissible block size `B : ℕ+` and cutoff `c : SU2 → ℝ` such that the dyadic tiled grid
`N = tiledSize B dyadicTiles`, physical periods `d = cellPeriod ℓ H`, spacing
`a = fixedSpacing d N`, and 1-loop coupling `β = step13Coupling d N` satisfy `Path`,
`CenteredRows`, `N * a = d`, `periodic.periods`, and `periodic.cells` for every
parity-respecting renormalization sequence `Z`. -/
theorem step13_centered_schedule {ℓ : ℝ} (hℓ : 0 < ℓ) {H : ℕ → ℕ}
    (hHpos : ∀ m, 0 < H m) (hHtop : Tendsto (fun m => (H m : ℝ)) atTop atTop) :
    ∃ (B : ℕ+) (c : SU2 → ℝ),
      ∀ (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ),
        (∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) →
        let N := tiledSize B dyadicTiles
        let d := cellPeriod ℓ H
        let a := fixedSpacing d N
        let β := step13Coupling d N
        Path c N a β Z ∧
        CenteredRows N c ∧
        (∀ m n, (N m n : ℝ) * a m n = d m) ∧
        Tendsto d atTop atTop ∧
        (∃ ℓ₀ > 0, ∀ᶠ i in atTop, ∃ k : ℕ, d i = 2 * (k : ℝ) * ℓ₀) := by
  obtain ⟨B₀, hgrid⟩ := centered_grid
  let B : ℕ+ := ⟨max B₀ 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right B₀ 1)⟩
  have hB : B₀ ≤ (B : ℕ) := le_max_left B₀ 1
  obtain ⟨c, hc⟩ := hgrid B hB
  refine ⟨B, c, fun Z hZ => ?_⟩
  have hdpos := cellPeriod_pos hℓ hHpos
  have hdtop := cellPeriod_tendsto hℓ hHtop
  have hNtop := tiled_growth B tendsto_dyadicTiles
  have hβtop := tendsto_step13Coupling hdpos hNtop
  obtain ⟨hPath, hCent, hLen⟩ :=
    hc (cellPeriod ℓ H) dyadicTiles (step13Coupling (cellPeriod ℓ H) (tiledSize B dyadicTiles))
      Z hdpos hdtop tendsto_dyadicTiles hβtop hZ
  exact ⟨hPath, hCent, hLen, hdtop, cellPeriod_cells hℓ H⟩

/-- Concrete triadic Step 13(b) choice discharging every choice clause of `LatticeLimit`
(`cutoff`, `positive`, `spacing`, `coupling`, `period`, `blocks`) and `PeriodicLaws`
(`periods`, `cells`) together with `CenteredRows` and exact fixed period `N * a = d`. -/
theorem step13_concrete_choice :
    ∃ (B : ℕ+) (c : SU2 → ℝ) (d : ℕ → ℝ) (M N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
      (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ),
      N = tiledSize B M ∧
      a = fixedSpacing d N ∧
      IsCutoff c ∧
      (∀ m n, 0 < a m n) ∧
      (∀ m, Tendsto (a m) atTop (𝓝 0)) ∧
      (∀ m, Tendsto (β m) atTop atTop) ∧
      (∀ R : ℝ, ∀ᶠ m in atTop, ∀ᶠ n in atTop, R ≤ (N m n : ℝ) * a m n) ∧
      (∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) ∧
      Path c N a β Z ∧
      CenteredRows N c ∧
      (∀ m n, (N m n : ℝ) * a m n = d m) ∧
      Tendsto d atTop atTop ∧
      (∃ ℓ > 0, ∀ᶠ i in atTop, ∃ H : ℕ, d i = 2 * (H : ℝ) * ℓ) := by
  have hHpos : ∀ m : ℕ, 0 < 3 ^ m := fun m => pow_pos (by decide) m
  have hHtop : Tendsto (fun m : ℕ => ((3 ^ m : ℕ) : ℝ)) atTop atTop := by
    simpa using (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3))
  obtain ⟨B, c, hsched⟩ := step13_centered_schedule zero_lt_one hHpos hHtop
  let Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ := fun _ _ => 1
  obtain ⟨hPath, hCent, hLen, hdtop, hcells⟩ := hsched Z identity_blocks
  refine ⟨B, c, triadicPeriod 1, dyadicTiles, tiledSize B dyadicTiles,
    fixedSpacing (triadicPeriod 1) (tiledSize B dyadicTiles),
    step13Coupling (triadicPeriod 1) (tiledSize B dyadicTiles), Z,
    rfl, rfl, hPath.cutoff, hPath.positive, hPath.spacing, hPath.coupling,
    hPath.period, hPath.blocks, hPath, hCent, hLen, hdtop, hcells⟩

/-! ## Countable label span (`AverageInputs.countable`) -/

/-- Any complex vector space spanned by a countable set satisfies `AverageInputs.countable`. -/
theorem countable_of_countable_span {V : Type} [AddCommGroup V] [Module ℂ V]
    {S : Set V} (hS : S.Countable) (hspan : Submodule.span ℂ S = ⊤) :
    ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤ := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => 0, ?_⟩
    rw [eq_top_iff, ← hspan]
    exact Submodule.span_mono (Set.empty_subset _)
  · obtain ⟨b, hb⟩ := hS.exists_eq_range hne
    exact ⟨b, hb ▸ hspan⟩

/-- Every finite-dimensional complex vector space satisfies `AverageInputs.countable`. -/
theorem countable_of_finiteDimensional (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] :
    ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤ := by
  let B := Module.finBasis ℂ V
  refine countable_of_countable_span (Set.countable_range B) ?_
  exact B.span_eq

/-- The target label space `Paper.Field → ℂ` satisfies `AverageInputs.countable`. -/
theorem countable_target_fields :
    ∃ b : ℕ → (Paper.Field → ℂ), Submodule.span ℂ (Set.range b) = ⊤ :=
  countable_of_finiteDimensional (Paper.Field → ℂ)

/-- Any graded union of finite-dimensional subspaces (e.g. local composite fields of
bounded scaling dimension / derivative order) satisfies `AverageInputs.countable`. -/
theorem countable_of_graded_finiteDimensional {V : Type} [AddCommGroup V] [Module ℂ V]
    (W : ℕ → Submodule ℂ V) (hfin : ∀ n, FiniteDimensional ℂ (W n))
    (hcov : (⨆ n, W n) = ⊤) :
    ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤ := by
  have hS : ∀ n, ∃ S : Set V, S.Countable ∧ Submodule.span ℂ S = W n := by
    intro n
    haveI := hfin n
    let B := Module.finBasis ℂ (W n)
    refine ⟨Set.range (fun i => (B i : V)), Set.countable_range _, ?_⟩
    have hmap : Submodule.map (W n).subtype (Submodule.span ℂ (Set.range B)) = W n := by
      rw [B.span_eq, Submodule.map_top, Submodule.range_subtype]
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    exact hmap
  choose S hSc hSsp using hS
  refine countable_of_countable_span (Set.countable_iUnion hSc) ?_
  rw [Submodule.span_iUnion]
  simp only [hSsp, hcov]

end
end TargetExactClauses
