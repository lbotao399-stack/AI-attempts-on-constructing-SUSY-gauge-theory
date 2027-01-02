import PathMaximum.Literal

/-! Every threshold on the maximum over nonempty prefixes costs one exponential, without a union bound. -/
namespace XuGap.PathMaximum
noncomputable section
open scoped BigOperators

open MeasureTheory Filter
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
variable {μ : Measure Y} {ν : Measure Z}
    {p a h : X → Y → ℝ} {q b k : Y → Z → ℝ}
variable [IsFiniteMeasure μ] (L : Law μ p a h)
    (F : Set (X × Y)) (hF : MeasurableSet F)
    {t : ℝ} (forced : ∀ w ∈ F, t ≤ h w.1 w.2)

include L in
omit [IsFiniteMeasure μ] in
theorem event (t : ℝ) : MeasurableSet {w : X × Y | t ≤ h w.1 w.2} :=
  measurableSet_le measurable_const L.high

include L hF forced in
theorem tail (x : X) :
    (∫ y in (fun y => (x,y)) ⁻¹' F, p x y ∂μ) ≤ Real.exp (-t) := by
  have e := hF.preimage (measurable_const (a:=x) |>.prodMk measurable_id)
  have i := cap_int (μ:=μ) L.toData x t
  rw [Real.exp_neg,← one_div]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  rw [← integral_mul_const]
  refine (setIntegral_mono_on ((integrable L.toData x).integrableOn.mul_const _)
    i.integrableOn e ?_).trans ((setIntegral_le_integral i (Eventually.of_forall
      fun y => mul_nonneg (L.positive x y) (Real.exp_pos _).le)).trans (L.stopped x t))
  intro y hy
  have b : t ≤ h x y := forced (x,y) hy
  rw [cap,if_pos b]

end
end XuGap.PathMaximum
#print axioms XuGap.PathMaximum.event
#print axioms XuGap.PathMaximum.tail
