import FoECov

/-!
# Control of the momentum cross terms in a zero-energy direction
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex
namespace EuclideanEnergy
variable {T : Theory}

open SUSYCone

theorem zero_mean (p : ∀ w : T.U.smooth, 0 ≤ (⟪(w : T.H),(T.U.P 0 w : T.H)⟫_ℂ).re)
    (v : T.U.smooth) (h : T.U.P 0 v = 0) (i : Fin 4) : mean T v i = 0 := by
  have a := Band.abs_le_of_cone (expectation p v) i
  rw [mean_apply T v 0,h,Submodule.coe_zero,inner_zero_right,Complex.zero_re] at a
  exact abs_nonpos_iff.mp a

theorem expand (v w : T.U.smooth) (i : Fin 4) (e : mean T v i = 0) (r : ℝ) :
    mean T ((r : ℂ) • v + w) i =
      r * (2 * (⟪(w : T.H),(T.U.P i v : T.H)⟫_ℂ).re) + mean T w i := by
  have a : ⟪(v : T.H),(T.U.P i w : T.H)⟫_ℂ = conj ⟪(w : T.H),(T.U.P i v : T.H)⟫_ℂ :=
    (Energy.P_symm T.U i w v).trans (inner_conj_symm _ _).symm
  rw [mean_apply] at e
  rw [mean_apply,mean_apply,map_add,map_smul]
  simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,a,conj_ofReal,add_re,mul_re,ofReal_re,ofReal_im,
    conj_re,e]
  ring

theorem annihilate (p : ∀ w : T.U.smooth, 0 ≤ (⟪(w : T.H),(T.U.P 0 w : T.H)⟫_ℂ).re)
    (v : T.U.smooth) (h : T.U.P 0 v = 0) (i : Fin 4) : T.U.P i v = 0 := by
  let w := T.U.P i v
  have k (r : ℝ) : r * (2 * ‖(w : T.H)‖ ^ 2) + mean T w i ≤ mean T w 0 := by
    have a := Band.abs_le_of_cone (expectation p ((r : ℂ) • v + w)) i
    rw [expand v w i (zero_mean p v h i),expand v w 0 (zero_mean p v h 0),h] at a
    change |r * (2 * (⟪(w : T.H),(w : T.H)⟫_ℂ).re) + mean T w i| ≤ _ at a
    simpa [inner_self_eq_norm_sq_to_K,pow_two] using (le_abs_self _).trans a
  apply Subtype.ext
  change (w : T.H) = 0
  apply Classical.byContradiction
  intro ne
  have s : 0 < 2 * ‖(w : T.H)‖ ^ 2 := by have := norm_pos_iff.mpr ne; positivity
  obtain ⟨r,e⟩ := exists_gt ((mean T w 0 - mean T w i) / (2 * ‖(w : T.H)‖ ^ 2))
  exact (not_lt_of_ge (k r)) (sub_lt_iff_lt_add.mp ((div_lt_iff₀ s).mp e))

#print axioms EuclideanEnergy.zero_mean
#print axioms EuclideanEnergy.expand
#print axioms EuclideanEnergy.annihilate
end EuclideanEnergy
