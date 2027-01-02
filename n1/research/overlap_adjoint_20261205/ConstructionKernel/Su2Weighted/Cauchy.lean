import Su2Weighted.Marks

/-! A one-link Cauchy bound with the actual direction length and an arbitrary constant subtraction, valid at coincident marks. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Z : Links n} {F : Links n → E} {a K : ℝ}

theorem line_at (Z D : Links n) (z : ℂ) :
    HasDerivAt (fun w : ℂ => Z + w • D) D z := by
  simpa only [one_smul] using ((hasDerivAt_id' z).smul_const D).const_add Z

theorem cauchy (d : Mark n) (ha : 0 < a) (hZ : ∀ e, ‖Z e‖ ≤ 2) (v : E)
    (h : ∀ W, Except d.1 W Z → ‖W-Z‖ ≤ a → AnalyticAt ℂ F W ∧ ‖F W - v‖ ≤ K) :
    ‖fderiv ℂ F Z (direction d Z)‖ ≤ K * (2 * ‖d.2‖ / a) := by
  by_cases he : ‖d.2‖ = 0
  · have hz : direction d Z = 0 := by ext; simp [direction,norm_eq_zero.mp he]
    rw [hz,map_zero,norm_zero,he,mul_zero,zero_div,mul_zero]
  let R := a / (2 * ‖d.2‖)
  have hn := lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)
  have hr : 0 < R := by unfold R; positivity
  let P := fun z : ℂ => Z + z • direction d Z
  have hp (z : ℂ) (hz : ‖z‖ ≤ R) : AnalyticAt ℂ F (P z) ∧ ‖F (P z)-v‖ ≤ K := by
    apply h _ (direction_support _ _ _)
    rw [show P z - Z = z • direction d Z by dsimp [P]; abel,norm_smul]
    exact (mul_le_mul hz (direction_norm _ _ hZ) (norm_nonneg _) hr.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  have hD : DifferentiableOn ℂ (fun z => F (P z)-v) (Metric.closedBall 0 R) := by
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    exact (((hp _ hz).1.differentiableAt.comp z
      (line_at Z (direction d Z) z).differentiableAt).sub_const v).differentiableWithinAt
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hD.diffContOnCl_ball (Set.Subset.rfl)) (C:=K) (by
      intro z hz
      rw [Metric.mem_sphere,dist_zero_right] at hz
      exact (hp z hz.le).2)
  have hz : AnalyticAt ℂ F Z := (h Z (fun _ _ => rfl) (by simpa using ha.le)).1
  have hd : HasDerivAt (fun z => F (P z) - v) (fderiv ℂ F Z (direction d Z)) 0 :=
    (hz.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℂ)
      (line_at Z (direction d Z) 0) (by simp)).sub_const v
  rw [hd.deriv] at hC
  exact hC.trans_eq (by unfold R; field_simp)

end XuGap.Su2Construction.Weighted
end
