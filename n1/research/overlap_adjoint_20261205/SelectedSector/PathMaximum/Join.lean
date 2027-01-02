import PathMaximum.Bound

/-! Concatenation keeps the full product space of link arrays. The second segment reads the preceding output and may use its whole recorded history. -/
namespace XuGap.PathMaximum
noncomputable section
open scoped BigOperators

open MeasureTheory Filter
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
variable {μ : Measure Y} {ν : Measure Z}
    {p a h : X → Y → ℝ} {q b k : Y → Z → ℝ}

def product (p : X → Y → ℝ) (q : Y → Z → ℝ) (x : X) (w : Y × Z) :=
  p x w.1 * q w.1 w.2

def finish (a : X → Y → ℝ) (b : Y → Z → ℝ) (x : X) (w : Y × Z) :=
  a x w.1 + b w.1 w.2

def highest (a h : X → Y → ℝ) (k : Y → Z → ℝ) (x : X) (w : Y × Z) :=
  max (h x w.1) (a x w.1 + k w.1 w.2)

theorem data (L : Data p a h) (R : Data q b k) :
    Data (product p q) (finish a b) (highest a h k) := by
  have f : Measurable (fun w : X × Y × Z => (w.1,w.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  refine ⟨(L.density.comp f).mul (R.density.comp measurable_snd),
    (L.last.comp f).add (R.last.comp measurable_snd),
    (L.high.comp f).max ((L.last.comp f).add (R.high.comp measurable_snd)),?_,?_,?_⟩
  · exact fun x w => le_max_of_le_right (add_le_add le_rfl (R.order w.1 w.2))
  · exact fun x w => mul_nonneg (L.positive x w.1) (R.positive w.1 w.2)
  · obtain ⟨C,c⟩ := L.bound
    obtain ⟨D,d⟩ := R.bound
    exact ⟨C*D,fun x w => mul_le_mul (c x w.1) (d w.1 w.2) (R.positive _ _)
      ((L.positive x w.1).trans (c _ _))⟩

end
end XuGap.PathMaximum
#print axioms XuGap.PathMaximum.product
#print axioms XuGap.PathMaximum.finish
#print axioms XuGap.PathMaximum.highest
#print axioms XuGap.PathMaximum.data
