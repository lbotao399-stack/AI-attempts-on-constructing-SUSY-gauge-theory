import XuGap.WardMassOrderObservations

/-!
# Independent draws are from the literal endpoint laws
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardMassOrder

variable (r : XuGap.ActualU1FiniteRegulator) {v h : ℝ}

def endpointLaw (v h : ℝ) := law r (Real.sqrt (step v h))

theorem endpoint_prob (hs : small v h) : IsProbabilityMeasure (endpointLaw r v h) :=
  normalized _ _ r.geometry.even (Real.sqrt_pos.mpr (step_range hs).1)

theorem endpoint_integral (hs : small v h) (g : r.gaugeConfig → ℝ) :
    (∫ U, g U ∂endpointLaw r v h) =
      (∫ U, weight r.beta (step v h) U * g U ∂linkMeasure r.geometry.n) / endpoint r v h :=
  marginal_real _ _ (Real.sqrt_pos.mpr (step_range hs).1) g

theorem reversal_eq (hs : small v h) (c : ℝ) :
    reversal r v h c = ∫ z, (event (score v h) c).indicator (fun _ => (1:ℝ)) z
      ∂(endpointLaw r v (-h)).prod (endpointLaw r v h) := by
  letI := links_probability r.geometry.n
  letI := endpoint_prob r hs
  letI := endpoint_prob r (small_neg hs)
  have hf := (score_cont (n := r.geometry.n) h hs.1 (central_lt hs)).measurable
  have hi := hit_integrable (weight_int r (step v (-h))) (weight_int r (step v h)) hf c
  have ha : MeasurableSet (event (score (n := r.geometry.n) v h) c) :=
    measurableSet_le (hf.comp measurable_snd) ((hf.comp measurable_fst).add_const c)
  rw [reversal,crossing,integral_prod _ hi,integral_prod _
    ((integrable_const _).indicator ha),endpoint_integral r (small_neg hs),pairTotal,
      mul_comm (endpoint r v (-h)),← div_div,← integral_div]
  congr 1
  apply integral_congr_ae
  filter_upwards with U
  rw [endpoint_integral r hs,← mul_div_assoc,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with V
  simp only [hit,Set.indicator,mul_one]
  split <;> simp

#print axioms XuGap.WardMassOrder.endpointLaw
#print axioms XuGap.WardMassOrder.endpoint_prob
#print axioms XuGap.WardMassOrder.endpoint_integral
#print axioms XuGap.WardMassOrder.reversal_eq

end XuGap.WardMassOrder
