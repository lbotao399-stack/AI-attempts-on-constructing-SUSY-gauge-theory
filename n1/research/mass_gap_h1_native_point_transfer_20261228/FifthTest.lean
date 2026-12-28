import D4Bridge.ShortTransfer

/-!
# Physical smearing at the original scale

The real four-dimensional volume contributes four powers of the scale.
The remaining inverse factor is the ratio between the desired fifth
power and the Jacobian. Both supports use the same open diamond.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert

private def dilator {E : ℝ} (hE : 0 < E) : Momentum ≃L[ℝ] Momentum where
  toFun x := E • x
  invFun x := E⁻¹ • x
  left_inv x := inv_smul_smul₀ hE.ne' x
  right_inv x := smul_inv_smul₀ hE.ne' x
  map_add' := smul_add _
  map_smul' c x := smul_comm _ c x
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

def fifthTest {E : ℝ} (hE : 0 < E) (f : SpaceTest) : SpaceTest :=
  (↑E⁻¹ : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (dilator hE) f

theorem fifth_apply {E : ℝ} (hE : 0 < E) (f : SpaceTest) (x : Momentum) :
    fifthTest hE f x = (↑E⁻¹ : ℂ) * f (E • x) := rfl

theorem fifth_local {E η : ℝ} (hE : 0 < E) {f : SpaceTest} (hf : LocalTest η f) :
    LocalTest (η/E) (fifthTest hE f) := by
  have hs : tsupport ⇑(fifthTest hE f) ⊆ dilator hE ⁻¹' tsupport ⇑f := by
    refine closure_minimal ?_ ((isClosed_tsupport _).preimage (dilator hE).continuous)
    intro x hx
    refine subset_closure (show E • x ∈ Function.support ⇑f from ?_)
    intro h
    exact hx (by rw [fifth_apply,h,mul_zero])
  intro x hx
  have h : |actualTimeProjection (E • x)| + ‖actualSpaceProjection (E • x)‖ < η :=
    hf (hs hx)
  rw [map_smul,map_smul,smul_eq_mul,abs_mul,abs_of_pos hE,norm_smul,Real.norm_of_nonneg hE.le,
    ← mul_add,mul_comm] at h
  exact (lt_div_iff₀ hE).mpr h

theorem compact_of_local {η : ℝ} {f : SpaceTest} (hf : LocalTest η f) :
    HasCompactSupport ⇑f := by
  apply (isCompact_closedBall (0:Momentum) (η*(1+‖actualTimeAxis‖))).of_isClosed_subset
    (isClosed_tsupport _)
  intro x hx
  have h : |actualTimeProjection x|+‖actualSpaceProjection x‖ < η := hf hx
  have h₁ : |actualTimeProjection x| ≤ η := by linarith [norm_nonneg (actualSpaceProjection x)]
  have h₂ : ‖actualSpaceProjection x‖ ≤ η := by linarith [abs_nonneg (actualTimeProjection x)]
  have h₃ : actualSpaceProjection x + actualTimeProjection x • actualTimeAxis = x :=
    sub_add_cancel x _
  rw [mem_closedBall,dist_zero_right]
  have b := norm_add_le (actualSpaceProjection x) (actualTimeProjection x • actualTimeAxis)
  rw [h₃,norm_smul,Real.norm_eq_abs] at b
  rw [mul_add,mul_one]
  exact b.trans (add_le_add h₂ (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)))

theorem fifth_integral {E : ℝ} (hE : 0 < E) (f : SpaceTest) (g : Momentum → ℂ) :
    (∫ x, fifthTest hE f x * g x) =
      ∫ y, f y * ((↑(E⁻¹ ^ 5) : ℂ) * g (E⁻¹ • y)) := by
  let q := fun y => f y * g (E⁻¹ • y)
  have h := (volume : Measure Momentum).integral_comp_smul_of_nonneg q E (hR:=hE.le)
  have hn : Module.finrank ℝ Momentum = 4 := by simp [Momentum,finrank_euclideanSpace]
  rw [hn,← Complex.coe_smul,smul_eq_mul] at h
  calc
    _ = (↑E⁻¹ : ℂ) * ∫ x, q (E • x) := by
      rw [← integral_const_mul]
      simp only [q,fifth_apply,inv_smul_smul₀ hE.ne',mul_assoc]
    _ = (↑(E⁻¹ ^ 5) : ℂ) * ∫ y, q y := by
      rw [h,← mul_assoc,← Complex.ofReal_mul,← inv_pow,← pow_succ']
    _ = _ := by
      rw [← integral_const_mul]
      simp only [q,mul_left_comm (↑(E⁻¹ ^ 5) : ℂ)]

#print axioms XuGap.NativeSchwartz.fifthTest
#print axioms XuGap.NativeSchwartz.fifth_apply
#print axioms XuGap.NativeSchwartz.fifth_local
#print axioms XuGap.NativeSchwartz.compact_of_local
#print axioms XuGap.NativeSchwartz.fifth_integral
end XuGap.NativeSchwartz
