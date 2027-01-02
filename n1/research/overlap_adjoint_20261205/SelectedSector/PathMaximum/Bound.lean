import PathMaximum.Law

/-! All integration is on the unconditioned probability space. Boundedness of the stopped exponential suffices regardless of the uncapped moment. -/
namespace XuGap.PathMaximum
noncomputable section
open scoped BigOperators

open MeasureTheory Filter
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
variable {μ : Measure Y} {ν : Measure Z}
    {p a h : X → Y → ℝ} {q b k : Y → Z → ℝ}
variable (L : Data p a h)

include L in
theorem row (x : X) : Measurable (p x) :=
  L.density.comp (measurable_const.prodMk measurable_id)

include L in
theorem cap_measurable (x : X) (t : ℝ) :
    Measurable (fun y => cap t (a x y) (h x y)) :=
  Measurable.ite (measurableSet_le measurable_const
    (L.high.comp (measurable_const.prodMk measurable_id))) measurable_const
    (L.last.comp (measurable_const.prodMk measurable_id))

include L in
theorem integrable [IsFiniteMeasure μ] (x : X) : Integrable (p x) μ := by
  obtain ⟨C,f⟩ := L.bound
  refine (integrable_const C).mono' (row L x).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (L.positive x y)]
  exact f x y

include L in
theorem cap_int [IsFiniteMeasure μ] (x : X) (t : ℝ) :
    Integrable (fun y => p x y * Real.exp (cap t (a x y) (h x y))) μ := by
  refine ((integrable L x).mul_const (Real.exp t)).mono'
    ((row L x).mul (cap_measurable L x t).exp).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (L.positive x y) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (cap_le (L.order x y) t)) (L.positive x y)

end
end XuGap.PathMaximum
#print axioms XuGap.PathMaximum.row
#print axioms XuGap.PathMaximum.cap_measurable
#print axioms XuGap.PathMaximum.integrable
#print axioms XuGap.PathMaximum.cap_int
