import Su2Construction.Definitions

/-! Adapted from n1/research/lattice_moves_20261230/LatticeMove/Move.lean
at 7b56eecdfacc9c327b71d1d26bb0ee3ee80b19ae (Hope7Happiness,
Claude Opus 5.6). Only the finite identities are needed. This file
does not import any reconstruction or mass-gap theorem. -/
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open scoped Matrix BigOperators
open MeasureTheory
noncomputable section
namespace XuGap.Su2Construction.Torus

set_option maxHeartbeats 1500000

variable {n : ℕ} [NeZero n]

theorem advance_retreat (x : Site n) (μ : Fin 4) : advance (retreat x μ) μ = x := by
  fin_cases μ <;> simp [advance, retreat]

theorem retreat_advance (x : Site n) (μ : Fin 4) : retreat (advance x μ) μ = x := by
  fin_cases μ <;> simp [advance, retreat]

/-- A symmetry of the lattice that keeps the four directions. -/
structure Move (n : ℕ) [NeZero n] where
  site : Site n ≃ Site n
  step : ∀ x μ, site (advance x μ) = advance (site x) μ
  sgn : Site n → ℂ
  sgn_sq : ∀ x, sgn x * sgn x = 1
  sgn_star : ∀ x, star (sgn x) = sgn x
  seam : ∀ x μ, spinSeam (site x) μ = sgn x * sgn (advance x μ) * spinSeam x μ

namespace Move
variable (τ : Move n)

theorem back (x : Site n) (μ : Fin 4) : τ.site (retreat x μ) = retreat (τ.site x) μ := by
  rw [← retreat_advance (τ.site (retreat x μ)) μ, ← τ.step, advance_retreat]

/-- The action on slots. -/
def slot : Slot n ≃ Slot n := Equiv.prodCongr τ.site (Equiv.refl _)

/-- The action on links. -/
def cfg (U : Config n) : Config n := fun l => U (τ.site l.1, l.2)
/-- The action on operators. -/
def conj : Op n ≃L[ℂ] Op n where
  toFun M := fun i j => τ.sgn i.1 * τ.sgn j.1 * M (τ.slot i) (τ.slot j)
  invFun M := fun i j => τ.sgn (τ.slot.symm i).1 * τ.sgn (τ.slot.symm j).1 * M (τ.slot.symm i) (τ.slot.symm j)
  map_add' M M' := by ext i j; simp [mul_add]
  map_smul' c M := by ext i j; simp; ring
  left_inv M := by
    ext i j
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    linear_combination (τ.sgn (τ.slot.symm j).1 * τ.sgn (τ.slot.symm j).1 * M i j) * τ.sgn_sq (τ.slot.symm i).1 +
      M i j * τ.sgn_sq (τ.slot.symm j).1
  right_inv M := by
    ext i j
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    linear_combination (τ.sgn j.1 * τ.sgn j.1 * M i j) * τ.sgn_sq i.1 + M i j * τ.sgn_sq j.1
  continuous_toFun := by
    refine continuous_matrix fun i j => ?_
    exact continuous_const.mul (continuous_apply_apply _ _)
  continuous_invFun := by
    refine continuous_matrix fun i j => ?_
    exact continuous_const.mul (continuous_apply_apply _ _)

theorem conj_apply (M : Op n) (i j : Slot n) : τ.conj M i j = τ.sgn i.1 * τ.sgn j.1 * M (τ.slot i) (τ.slot j) := rfl

theorem conj_mul (M M' : Op n) : τ.conj (M * M') = τ.conj M * τ.conj M' := by
  ext i j
  rw [conj_apply, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp τ.slot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conj_apply, conj_apply]
  linear_combination (-(τ.sgn i.1 * τ.sgn j.1 * M (τ.slot i) (τ.slot k) * M' (τ.slot k) (τ.slot j))) * τ.sgn_sq k.1

theorem conj_star (M : Op n) : τ.conj (star M) = star (τ.conj M) := by
  ext i j
  rw [Matrix.star_apply, conj_apply, conj_apply, Matrix.star_apply, star_mul', star_mul', τ.sgn_star, τ.sgn_star]
  ring

theorem conj_liftSpin (S : Matrix (Fin 4) (Fin 4) ℂ) : τ.conj (liftSpin S) = liftSpin S := by
  ext i j
  rw [conj_apply]
  simp only [liftSpin, slot, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, EmbeddingLike.apply_eq_iff_eq]
  by_cases h : i.1 = j.1
  · rw [h, τ.sgn_sq, one_mul]
  · simp [h]

theorem conj_one : τ.conj (1 : Op n) = 1 := by
  ext i j
  rw [conj_apply]
  by_cases h : i = j
  · subst h; simp [τ.sgn_sq]
  · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (τ.slot.injective.ne h), mul_zero]

theorem conj_pow (M : Op n) (k : ℕ) : τ.conj (M ^ k) = τ.conj M ^ k := by
  induction k with
  | zero => simp [conj_one]
  | succ k ih => rw [pow_succ, conj_mul, ih, pow_succ]

theorem conj_shift (U : Config n) (μ : Fin 4) : τ.conj (shift U μ) = shift (τ.cfg U) μ := by
  ext i j
  rw [conj_apply]
  simp only [shift, slot, cfg, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, ← τ.step,
    EmbeddingLike.apply_eq_iff_eq]
  by_cases h : j.1 = advance i.1 μ
  · by_cases h' : i.2.1 = j.2.1
    · simp only [h, h', and_self, if_true]
      rw [τ.seam]
      linear_combination (spinSeam i.1 μ * (adjColor (U (τ.site i.1, μ)) i.2.2 j.2.2 : ℂ)) *
        (τ.sgn (advance i.1 μ) * τ.sgn (advance i.1 μ) * τ.sgn_sq i.1 + τ.sgn_sq (advance i.1 μ))
    · simp [h']
  · simp [h]

theorem conj_lap (U : Config n) (μ : Fin 4) : τ.conj (wilsonLap U μ) = wilsonLap (τ.cfg U) μ := by
  simp only [wilsonLap, map_sub, map_smul, map_add, conj_star, conj_shift, conj_one]

theorem conj_diff (U : Config n) (μ : Fin 4) : τ.conj (wilsonDiff U μ) = wilsonDiff (τ.cfg U) μ := by
  simp only [wilsonDiff, map_sub, map_smul, conj_star, conj_shift]

theorem conj_H (U : Config n) : τ.conj (wilsonH U) = wilsonH (τ.cfg U) := by
  simp only [wilsonH, wilsonX, chir, conj_mul, conj_liftSpin, map_add, map_neg, conj_one, map_sum, conj_lap, conj_diff]

theorem conj_slack (H : Op n) : τ.conj (slack H) = slack (τ.conj H) := by
  simp only [slack, map_sub, map_smul, conj_one, conj_pow]

theorem conj_polarity (H : Op n) : τ.conj (polarity H) = polarity (τ.conj H) := by
  unfold polarity
  rw [conj_mul, map_smul, ContinuousLinearEquiv.map_tsum]
  simp only [map_smul, conj_pow, conj_slack]

theorem conj_majorana (U : Config n) (m : ℝ) : τ.conj (majoranaMatrix U m) = majoranaMatrix (τ.cfg U) m := by
  simp only [majoranaMatrix, charge, massive, overlap, chir, conj_mul, conj_liftSpin, map_add, map_smul, conj_one,
    conj_polarity, conj_H]

theorem majorana_slot (U : Config n) (m : ℝ) (i j : Slot n) :
    majoranaMatrix U m (τ.slot i) (τ.slot j) = τ.sgn i.1 * τ.sgn j.1 * majoranaMatrix (τ.cfg U) m i j := by
  rw [← conj_majorana, conj_apply]
  linear_combination (-(τ.sgn j.1 * τ.sgn j.1 * majoranaMatrix U m (τ.slot i) (τ.slot j))) * τ.sgn_sq i.1 -
    majoranaMatrix U m (τ.slot i) (τ.slot j) * τ.sgn_sq j.1
theorem plaquette_cfg (U : Config n) (x : Site n) (μ ν : Fin 4) :
    plaquette (τ.cfg U) x μ ν = plaquette U (τ.site x) μ ν := by
  simp only [plaquette, cfg, τ.step]

theorem density_cfg (β : ℝ) (U : Config n) : gaugeDensity β (τ.cfg U) = gaugeDensity β U := by
  unfold gaugeDensity
  simp only [plaquette_cfg]
  exact Equiv.prod_comp τ.site fun x => ∏ μ : Fin 4, ∏ ν : Fin 4, if μ < ν then plaquetteWeight β (plaquette U x μ ν) else 1

/-- The action on links as an equivalence. -/
def links : Link n ≃ Link n := Equiv.prodCongr τ.site (Equiv.refl _)

/-- The product Haar measure does not change under a permutation of the links. -/
theorem integral_links (e : Link n ≃ Link n) (F : Config n → ℂ) :
    ∫ U, F (fun l => U (e l)) ∂linkMeasure n = ∫ U, F U ∂linkMeasure n := by
  have h := measurePreserving_piCongrLeft (fun _ : Link n => gaugeHaar) e.symm
  have h' := h.integral_comp' (g := F)
  rw [linkMeasure, ← h']
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => congrArg F ?_)
  funext l
  rw [MeasurableEquiv.coe_piCongrLeft]
  have := Equiv.piCongrLeft_apply_apply (fun _ : Link n => SU2) e.symm U (e l)
  rw [Equiv.symm_apply_apply] at this
  exact this.symm

theorem integral_cfg (F : Config n → ℂ) : ∫ U, F (τ.cfg U) ∂linkMeasure n = ∫ U, F U ∂linkMeasure n :=
  integral_links τ.links F

end Move
end XuGap.Su2Construction.Torus
