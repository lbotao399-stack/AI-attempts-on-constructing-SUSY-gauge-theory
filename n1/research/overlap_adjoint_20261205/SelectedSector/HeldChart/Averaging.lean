import HeldChart.Inversion

/-! Averaging the overlap of two chart sets in both orders determines the Haar density without a choice of volume normalization. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set
open scoped ENNReal

variable {s t : Set (Fin 3 → ℝ)}
    (p : ∀ x ∈ s, admissible x) (q : ∀ y ∈ t, admissible y)
    (hs : MeasurableSet s) (ht : MeasurableSet t)

include q ht in
theorem average (s : Set (Fin 3 → ℝ)) :
    Measurable (fun V => weight (region s t V)) ∧
    (∫⁻ V, weight (region s t V) ∂gaugeHaar) = weight s * gaugeHaar (link '' t) := by
  have h := image_measurable q ht
  let f := (link '' t).indicator (1 : SU2 → ℝ≥0∞)
  have mf : Measurable f := measurable_const.indicator h
  let a := fun x => ENNReal.ofReal (jac x)
  have ma : Measurable a := jac_smooth.continuous.measurable.ennreal_ofReal
  let b := fun V x => a x * f (link x * V)
  have mb : Measurable (Function.uncurry b) :=
    (ma.comp measurable_snd).mul
      (mf.comp ((continuous_link.measurable.comp measurable_snd).mul measurable_fst))
  have e : (fun V => weight (region s t V)) = fun V => ∫⁻ x in s, b V x :=
    funext (region_integral q ht)
  rw [e]
  refine ⟨mb.lintegral_prod_right,?_⟩
  rw [lintegral_lintegral_swap mb.aemeasurable]
  have eq (x : Fin 3 → ℝ) : (∫⁻ V, b V x ∂gaugeHaar) = a x * gaugeHaar (link '' t) := by
    unfold b
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_mul_left_eq_self f,lintegral_indicator_one h]
  simp_rw [eq]
  exact lintegral_mul_const _ ma

include p q hs ht in
theorem normalized :
    weight s * gaugeHaar (link '' t) = weight t * gaugeHaar (link '' s) := by
  rw [← (average q ht s).2,← (average p hs t).2,← invert _ (average p hs t).1]
  exact lintegral_congr fun V => (shift_weight p q hs ht V).symm

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.average
#print axioms XuGap.HeldChart.normalized
