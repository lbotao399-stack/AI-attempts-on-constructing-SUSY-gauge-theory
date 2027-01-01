import MayerRoots.Small

/-! The integrability argument works with almost-everywhere convergence. An arbitrary measurable insertion needs no pointwise convergence hypothesis. -/
namespace XuGap.MayerRoots
noncomputable section
open scoped BigOperators

open MeasureTheory
open scoped ENNReal
variable {X J : Type} [MeasurableSpace X] [Countable J] {ν : Measure X} {B : ℝ}
    {F : J → X → ℂ}

def Exchange (ν : Measure X) (B : ℝ) (F : J → X → ℂ) : Prop :=
  (∀ᵐ z ∂ν, Summable (fun i => ‖F i z‖)) ∧
  Integrable (fun z => ∑' i, F i z) ν ∧
  HasSum (fun i => ∫ z, F i z ∂ν) (∫ z, ∑' i, F i z ∂ν) ∧
  (∫ z, ‖∑' i, F i z‖ ∂ν) ≤ B ∧ ‖∫ z, ∑' i, F i z ∂ν‖ ≤ B

theorem exchange (h : ∀ i, Integrable (F i) ν)
    (s : Summable (fun i => ∫ z, ‖F i z‖ ∂ν)) (b : (∑' i, ∫ z, ‖F i z‖ ∂ν) ≤ B) :
    Exchange ν B F := by
  have e : (∫⁻ z, ∑' i, ‖F i z‖ₑ ∂ν) =
      ENNReal.ofReal (∑' i, ∫ z, ‖F i z‖ ∂ν) := by
    rw [lintegral_tsum (fun i => (h i).1.enorm)]
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (h _)]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) s).symm
  have d := lintegral_mono (μ:=ν) (fun z => MayerSeries.sum_norm (fun i => F i z))
  rw [e] at d
  have m : Integrable (fun z => ∑' i, F i z) ν := by
    refine ⟨AEStronglyMeasurable.tsum (fun i => (h i).1),?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    exact d.trans_lt ENNReal.ofReal_lt_top
  have q : (∫ z, ‖∑' i, F i z‖ ∂ν) ≤ B := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm m] at d
    exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg
      (fun i => integral_nonneg (μ:=ν) fun z => norm_nonneg (F i z)))).mp d |>.trans b
  refine ⟨?_,m,hasSum_integral_of_summable_integral_norm h s,q,
    (norm_integral_le_integral_norm _).trans q⟩
  have a := ae_lt_top' (AEMeasurable.tsum (fun i => (h i).1.enorm))
    (e.trans_ne ENNReal.ofReal_ne_top)
  exact a.mono fun z hz => tsum_enorm_ne_top_iff_summable_norm.mp hz.ne

end
end XuGap.MayerRoots
#print axioms XuGap.MayerRoots.Exchange
#print axioms XuGap.MayerRoots.exchange
