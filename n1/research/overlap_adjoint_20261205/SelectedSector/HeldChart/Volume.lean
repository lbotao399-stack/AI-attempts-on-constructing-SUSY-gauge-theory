import HeldChart.Translation

/-! The density relative to its value at the identity comes from the derivative of right translation back to that identity. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff

theorem inverse_link (x : Fin 3 → ℝ) : fundamental (link x)⁻¹ = exp (lie (-x)) := by
  change (exp (lie x))ᴴ = _
  rw [← Matrix.exp_conjTranspose, ← Matrix.star_eq_conjTranspose, skew, map_neg]

theorem smooth_return : ContDiff ℝ ∞
    (Function.uncurry (fun x => translation (link x)⁻¹)) := by
  have e : Function.uncurry (fun x => translation (link x)⁻¹) =
      fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => logarithm (exp (lie p.2) * exp (lie (-p.1))) := by
    funext p
    rw [← inverse_link]
    rfl
  rw [e]
  exact smooth_log.comp ((smooth_exp.comp (lie.contDiff.comp contDiff_snd)).mul
    (smooth_exp.comp (lie.contDiff.comp contDiff_fst.neg)))

theorem smooth_product {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : E → ι → ℝ) (h : ∀ i, ContDiff ℝ ∞ (fun x => f x i)) :
    ContDiff ℝ ∞ (fun x => ∏ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiff_const
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (h i).mul ih

theorem det_smooth {ι E : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → (ι → ℝ) →L[ℝ] (ι → ℝ)} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => (f x).det) := by
  have e (x : E) : (f x).det = (LinearMap.toMatrix' (f x).toLinearMap).det :=
    (LinearMap.det_toMatrix' _).symm
  simp_rw [e,Matrix.det_apply',LinearMap.toMatrix'_apply]
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply smooth_product
  intro i
  exact (ContinuousLinearMap.proj (σ i) : (ι → ℝ) →L[ℝ] ℝ).contDiff.comp (h.clm_apply (contDiff_const (c := Pi.single i 1)))

theorem smooth_volume : ContDiff ℝ ∞ volumeFactor :=
  det_smooth (smooth_return.fderiv contDiff_id (by simp))

theorem positive_volume : ∀ᶠ x in 𝓝 0, 0 < volumeFactor x :=
  smooth_volume.continuous.continuousAt.eventually (lt_mem_nhds (by rw [origin_volume]; exact zero_lt_one))

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.inverse_link
#print axioms XuGap.HeldChart.smooth_return
#print axioms XuGap.HeldChart.smooth_product
#print axioms XuGap.HeldChart.det_smooth
#print axioms XuGap.HeldChart.smooth_volume
#print axioms XuGap.HeldChart.positive_volume
