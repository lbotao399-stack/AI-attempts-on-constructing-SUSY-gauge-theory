import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace XuGap.NativeProfileMarginal947

noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def marginal (a b : ℝ) (f : H × ℝ → E) (x : H) : E :=
  ∫ t in Icc a b, f (x,t)

def partialX (f : H × ℝ → E) (z : H × ℝ) : H →L[ℝ] E :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ H ℝ)

omit [FiniteDimensional ℝ H] in
theorem partialX_smooth (f : H × ℝ → E) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialX f) := by
  unfold partialX
  exact (hf.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_comp contDiff_const

theorem marginal_hasFDerivAt (a b : ℝ) (f : H × ℝ → E)
    (hf : ContDiff ℝ ∞ f) (x : H) :
    HasFDerivAt (marginal a b f)
      (∫ t in Icc a b, partialX f (x,t)) x := by
  let μ := volume.restrict (Icc a b)
  have hD := partialX_smooth f hf
  have hFcont (y : H) : Continuous (fun t : ℝ => f (y,t)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hDcont (y : H) : Continuous (fun t : ℝ => partialX f (y,t)) :=
    hD.continuous.comp (continuous_const.prodMk continuous_id)
  have hk : IsCompact (Metric.closedBall x 1 ×ˢ Icc a b) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hD.continuous.continuousOn
  change HasFDerivAt (fun y => ∫ t, f (y,t) ∂μ)
    (∫ t, partialX f (x,t) ∂μ) x
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun y t => partialX f (y,t)) (bound := fun _ => B)
    (ε := (1 : ℝ)) zero_lt_one
  · exact Filter.Eventually.of_forall fun y => (hFcont y).aestronglyMeasurable
  · exact (hFcont x).continuousOn.integrableOn_compact isCompact_Icc
  · exact (hDcont x).aestronglyMeasurable
  · change ∀ᵐ t ∂volume.restrict (Icc a b), ∀ y ∈ Metric.ball x 1,
        ‖partialX f (y,t)‖ ≤ B
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht y hy
    exact hB (y,t) ⟨Metric.ball_subset_closedBall hy,ht⟩
  · change Integrable (fun _ : ℝ => B) (volume.restrict (Icc a b))
    exact continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  · exact Filter.Eventually.of_forall fun t y _ => by
      exact ((hf.differentiable (by simp) (y,t)).hasFDerivAt.comp y
        (hasFDerivAt_prodMk_left y t))

theorem marginal_derivative_apply (a b : ℝ) (f : H × ℝ → E)
    (hf : ContDiff ℝ ∞ f) (x v : H) :
    fderiv ℝ (marginal a b f) x v = ∫ t in Icc a b, partialX f (x,t) v := by
  rw [(marginal_hasFDerivAt a b f hf x).fderiv]
  apply ContinuousLinearMap.integral_apply
  exact ((partialX_smooth f hf).continuous.comp
    (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_Icc

theorem marginal_smooth_nat (n : ℕ) (a b : ℝ) (f : H × ℝ → E)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ n (marginal a b f) := by
  induction n generalizing f with
  | zero =>
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
        (marginal_hasFDerivAt a b f hf x).continuousAt)
  | succ n ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
      refine ⟨fun x => (marginal_hasFDerivAt a b f hf x).differentiableAt, by simp, ?_⟩
      intro v
      have hv : ContDiff ℝ ∞ (fun z : H × ℝ => partialX f z v) :=
        (partialX_smooth f hf).clm_apply contDiff_const
      have he : (fun x => fderiv ℝ (marginal a b f) x v) =
        marginal a b (fun z : H × ℝ => partialX f z v) := by
        funext x
        exact marginal_derivative_apply a b f hf x v
      rw [he]
      exact ih _ hv

theorem marginal_smooth (a b : ℝ) (f : H × ℝ → E)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (marginal a b f) := by
  apply contDiff_iff_forall_nat_le.mpr
  intro n _
  exact marginal_smooth_nat n a b f hf

end
end XuGap.NativeProfileMarginal947

#print axioms XuGap.NativeProfileMarginal947.partialX_smooth
#print axioms XuGap.NativeProfileMarginal947.marginal_hasFDerivAt
#print axioms XuGap.NativeProfileMarginal947.marginal_derivative_apply
#print axioms XuGap.NativeProfileMarginal947.marginal_smooth_nat
#print axioms XuGap.NativeProfileMarginal947.marginal_smooth
