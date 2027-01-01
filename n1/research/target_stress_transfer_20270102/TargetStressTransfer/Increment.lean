import TargetStressTransfer.Support

/-! Low transfer via a first moment of the original smooth kernel. All four components are used before estimating the norm. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
open MeasureTheory
open scoped SchwartzMap LineDeriv ComplexConjugate ContDiff
theorem directions (D : E4 →L[ℝ] ℂ) {B : ℝ} (p : 0 ≤ B)
    (a : ∀ μ, ‖D (axis μ)‖ ≤ B) : ‖D‖ ≤ 4 * B := by
  apply D.opNorm_le_bound (by positivity)
  intro x
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  conv_lhs => rw [← e.sum_repr x,map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 4, ‖x‖ * B := by
      apply Finset.sum_le_sum
      intro μ _
      rw [map_smul,norm_smul]
      have b : ‖(e.repr x) μ‖ ≤ ‖x‖ :=
        (PiLp.norm_apply_le _ _).trans_eq (e.repr.norm_map x)
      rw [show e μ = axis μ from EuclideanSpace.basisFun_apply _ _ _]
      exact mul_le_mul b (a μ) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp;ring

theorem increment (sp : U.SpectrumIn forwardCone) {F : ℝ} {A : Op} (h : supported U F A)
    {G : ℝ} (p : 0 ≤ G) (a : ∀ μ, ‖changeBy (momentum U F μ) A‖ ≤ G)
    (v w : H) (x : E4) :
    ‖entry U A v w x - ⟪v,A w⟫_ℂ‖ ≤ 4 * (‖v‖ * (G * ‖w‖)) * ‖x‖ := by
  have d : ∀ y, ‖fderiv ℝ (entry U A v w) y‖ ≤ 4 * (‖v‖ * (G * ‖w‖)) := by
    intro y
    apply directions _ (by positivity)
    intro μ
    rw [derivative U sp h,norm_mul,phase_norm,one_mul]
    exact (entry_bound U _ _ _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (a μ) (norm_nonneg _)) (norm_nonneg _))
  have r := (convex_univ : Convex ℝ (Set.univ : Set E4)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => smooth_entry U sp h v w y) (fun y _ => d y) (Set.mem_univ 0) (Set.mem_univ x)
  simpa only [sub_zero, entry,neg_zero,Move.trans_zero] using r

end
end TargetStressTransfer

#print axioms TargetStressTransfer.directions
#print axioms TargetStressTransfer.increment
