import LatticeMove.Substitution

/-!
# Moves of the lattice

A `Move` is a permutation of the sites that commutes with every step, with a sign at each site that carries the
antiperiodic seam to its image. It acts on the links, on the overlap operator, on the gauge weight and on every local
polynomial. The normalized expectation of U01 does not change.
-/

open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01 LatticeGap LatticeDag.Exchange
open scoped Matrix BigOperators
open MeasureTheory
noncomputable section
namespace LatticeMove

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

/-- The action on observables. -/
def sub : Obs n →ₐ[ℂ] Obs n := subst τ.slot fun i => τ.sgn i.1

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

/-- The Jacobian of a move. -/
def jacobian : ℂ := jac τ.slot fun i => τ.sgn i.1

theorem jacobian_ne : τ.jacobian ≠ 0 :=
  jac_ne_zero _ fun i h => by simpa [h] using τ.sgn_sq i.1

theorem berezin_sub (U : Config n) (m : ℝ) (x : Obs n) :
    berezin U m (τ.sub x) = τ.jacobian * berezin (τ.cfg U) m x := by
  rw [berezin_eq, berezin_eq]
  exact berezinOf_subst _ _ (τ.majorana_slot U m) x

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

theorem vacuum_eq (U : Config n) (m : ℝ) : vacuum U m = berezin U m 1 := by
  have h : (1 : Obs n) = mon [] := rfl
  rw [h, berezin_mon, ← fieldWord_empty]
  congr 1
  funext j; exact Fin.elim0 j

/-- The integral before the division. -/
theorem raw_move (β m : ℝ) (O : Config n → Obs n) :
    ∫ U, (gaugeDensity β U : ℂ) * berezin U m (τ.sub (O (τ.cfg U))) ∂linkMeasure n =
      τ.jacobian * ∫ U, (gaugeDensity β U : ℂ) * berezin U m (O U) ∂linkMeasure n := by
  rw [← integral_cfg τ fun U => (gaugeDensity β U : ℂ) * berezin U m (O U), ← integral_const_mul]
  congr 1
  funext U
  rw [berezin_sub, density_cfg]; ring

/-- **The normalized expectation is invariant under every move.** -/
theorem expect_move (β m : ℝ) (O : Config n → Obs n) :
    expect β m (fun U => τ.sub (O (τ.cfg U))) = expect β m O := by
  have hd : denominator (n := n) β m = τ.jacobian * denominator (n := n) β m := by
    have := τ.raw_move β m fun _ => 1
    simp only [map_one] at this
    simpa only [denominator, vacuum_eq] using this
  unfold expect
  rw [raw_move]
  by_cases h0 : denominator (n := n) β m = 0
  · simp [h0]
  · have : τ.jacobian = 1 := mul_right_cancel₀ h0 (by rw [one_mul, ← hd])
    rw [this, one_mul]

/-! ## Local polynomials -/

theorem holonomy_cfg (U : Config n) (x : Site n) (ss : List Step) :
    holonomy (τ.cfg U) x ss = holonomy U (τ.site x) ss := by
  induction ss generalizing x with
  | nil => rfl
  | cons s ss ih =>
    have h1 : τ.site (move x s) = move (τ.site x) s := by unfold move; split; exacts [τ.step _ _, τ.back _ _]
    simp only [holonomy, ih, h1, edge, cfg, τ.back]

theorem curvature_cfg (U : Config n) (x : Site n) (ρ σ : Fin 4) (a : Fin 3) :
    curvatureCoord (τ.cfg U) x ρ σ a = curvatureCoord U (τ.site x) ρ σ a := by
  simp only [curvatureCoord, clover, holonomy_cfg]

theorem colorDiff_cfg (U : Config n) (μ : Fin 4) (v : Site n → Fin 3 → ℂ) :
    colorDiff (τ.cfg U) μ (fun x => v (τ.site x)) = fun x => colorDiff U μ v (τ.site x) := by
  funext x a
  simp only [colorDiff, cfg, τ.step, τ.back]

theorem colorDiffs_cfg (U : Config n) (ds : List (Fin 4)) (v : Site n → Fin 3 → ℂ) :
    ds.foldr (colorDiff (τ.cfg U)) (fun x => v (τ.site x)) = fun x => ds.foldr (colorDiff U) v (τ.site x) := by
  induction ds with
  | nil => rfl
  | cons μ ds ih => rw [List.foldr_cons, ih, colorDiff_cfg, List.foldr_cons]

theorem spinDiffs_cfg (U : Config n) (ds : List (Fin 4)) : τ.conj (spinDiffs U ds) = spinDiffs (τ.cfg U) ds := by
  unfold spinDiffs
  induction ds with
  | nil => exact τ.conj_one
  | cons μ ds ih => rw [List.foldr_cons, List.foldr_cons, conj_mul, ih, conj_diff]

theorem sub_row (f : Slot n → ℂ) : τ.sub (row f) = row fun i => τ.sgn (τ.slot.symm i).1 * f (τ.slot.symm i) := by
  rw [row, row, map_sum]
  conv_rhs => rw [← Equiv.sum_comp τ.slot]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, sub, subst, FreeAlgebra.lift_ι_apply, Equiv.symm_apply_apply, smul_smul, mul_comm]

theorem factorAt_site (U : Config n) (x : Site n) (hx : τ.sgn x = 1) (p : Factor) :
    factorAt U (τ.site x) p = τ.sub (factorAt (τ.cfg U) x p) := by
  obtain ⟨⟨ds, ρ, σ⟩ | ⟨ds, α⟩, a⟩ := p
  · simp only [factorAt, AlgHom.commutes, curvature_cfg]
    rw [τ.colorDiffs_cfg U ds fun y b => (curvatureCoord U y ρ σ b : ℂ)]
  · simp only [factorAt, sub_row, ← spinDiffs_cfg]
    congr 1
    funext i
    rw [conj_apply, Equiv.apply_symm_apply, hx]
    have := τ.sgn_sq (τ.slot.symm i).1
    change spinDiffs U ds (τ.slot (x, α, a)) i = _
    linear_combination (-(spinDiffs U ds (τ.slot (x, α, a)) i)) * this

/-- A polynomial at the image of a site. -/
theorem polyAt_site (a : ℝ) (U : Config n) (x : Site n) (hx : τ.sgn x = 1) (P : Raw) :
    polyAt a U (τ.site x) P = τ.sub (polyAt a (τ.cfg U) x P) := by
  have : polyAt a U (τ.site x) = τ.sub.comp (polyAt a (τ.cfg U) x) := by
    refine FreeAlgebra.hom_ext (funext fun p => ?_)
    simp only [Function.comp_apply, AlgHom.comp_apply, polyAt, FreeAlgebra.lift_ι_apply, map_smul, τ.factorAt_site U x hx]
  rw [this]; rfl

end Move
end LatticeMove
