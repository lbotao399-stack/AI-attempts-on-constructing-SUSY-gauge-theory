import PathMaximum.Compose

/-! Choose a test using the recorded past. Both choices retain exactly the same physical transition density. -/
namespace XuGap.PathMaximum
noncomputable section
open scoped BigOperators

open MeasureTheory Filter
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
variable {μ : Measure Y} {ν : Measure Z}
    {p a h : X → Y → ℝ} {q b k : Y → Z → ℝ}

open scoped Classical

def choose (F : Set X) (a b : X → Y → ℝ) (x : X) : Y → ℝ :=
  if x ∈ F then a x else b x

theorem measurable_choice {F : Set X} (hF : MeasurableSet F)
    {u v : X → Y → ℝ} (hu : Measurable (Function.uncurry u)) (hv : Measurable (Function.uncurry v)) :
    Measurable (Function.uncurry (choose F u v)) := by
  have t : Function.uncurry (choose F u v) = fun w : X × Y =>
      if w.1 ∈ F then u w.1 w.2 else v w.1 w.2 := by
    funext w
    simp only [Function.uncurry,choose,ite_apply]
  rw [t]
  exact Measurable.ite (hF.preimage measurable_fst) hu hv

theorem branch {F : Set X} (hF : MeasurableSet F) {r s : X → Y → ℝ}
    (L : Law μ p a h) (R : Law μ p r s) :
    Law μ p (choose F a r) (choose F h s) := by
  refine ⟨⟨L.density,measurable_choice hF L.last R.last,
    measurable_choice hF L.high R.high,?_,L.positive,L.bound⟩,L.mass,?_⟩
  · intro x y
    by_cases e : x ∈ F
    · simpa only [choose,if_pos e] using L.order x y
    · simpa only [choose,if_neg e] using R.order x y
  intro x t
  by_cases e : x ∈ F
  · simpa only [choose,if_pos e] using L.stopped x t
  · simpa only [choose,if_neg e] using R.stopped x t

end
end XuGap.PathMaximum
#print axioms XuGap.PathMaximum.choose
#print axioms XuGap.PathMaximum.measurable_choice
#print axioms XuGap.PathMaximum.branch
