import PathMaximum.Mass

/-! Concatenate segments with no dependence on the number of intermediate tests. For the surviving paths shift the threshold by the exact preceding sum. -/
namespace XuGap.PathMaximum
noncomputable section
open scoped BigOperators

open MeasureTheory Filter
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
variable {μ : Measure Y} {ν : Measure Z}
    {p a h : X → Y → ℝ} {q b k : Y → Z → ℝ}
local notation "pp" => product p q
local notation "aa" => finish a b
local notation "hh" => highest a h k
variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (L : Law μ p a h) (R : Law ν q b k)

include L R in
theorem join : Law (μ.prod ν) pp aa hh := by
  have d := data L.toData R.toData
  refine ⟨d,mass L R,?_⟩
  intro x t
  have e := cap_int (μ:=μ.prod ν) d x t
  rw [integral_prod _ e]
  exact (integral_mono e.integral_prod_left (cap_int L.toData x t)
    (fun y => conditional R x y t (L.positive x y))).trans (L.stopped x t)

variable {W : Type} [MeasurableSpace W]

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem pull (f : W → X) (hf : Measurable f) (T : Law μ p a h) :
    Law μ (p ∘ f) (a ∘ f) (h ∘ f) := by
  have e : Measurable (fun w : W × Y => (f w.1,w.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  obtain ⟨C,c⟩ := T.bound
  exact ⟨⟨T.density.comp e,T.last.comp e,T.high.comp e,
    fun x => T.order (f x),fun x => T.positive (f x),C,fun x => c (f x)⟩,
    fun x => T.mass (f x),fun x => T.stopped (f x)⟩

end
end XuGap.PathMaximum
#print axioms XuGap.PathMaximum.join
#print axioms XuGap.PathMaximum.pull
