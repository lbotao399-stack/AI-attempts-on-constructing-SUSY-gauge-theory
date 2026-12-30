import XuGap.WardMassOrderCompare

/-!
# Order comparisons with errors outside an exceptional set
-/

noncomputable section
open MeasureTheory
namespace XuGap.WardMassOrder

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {p q f : X → ℝ} {c : ℝ}

def compareAt (μ : Measure X) (f g : X → ℝ) (c : ℝ) :=
  ∫ z, {z | g z ≤ f z + c}.indicator (fun _ => (1:ℝ)) z ∂μ

theorem comparison_int [IsFiniteMeasure μ] (hf : Measurable f) (hg : Measurable g)
    (c : ℝ) : Integrable ({z | g z ≤ f z + c}.indicator (fun _ => (1:ℝ))) μ :=
  (integrable_const _).indicator (measurableSet_le hg (hf.add_const c))

theorem comparison_error [IsFiniteMeasure μ] (hf : Measurable f) (hq : Measurable q)
    (hg : Measurable g) (hp : Measurable p) {e d : ℝ} {b : X → ℝ} (hi : Integrable b μ)
    (hb : ∀ x, 0 ≤ b x)
    (hl : ∀ x, b x < 1 → p x ≤ f x + e) (hu : ∀ x, b x < 1 → g x ≤ q x + d) (c : ℝ) :
    compareAt μ p q c ≤ compareAt μ f g (c+e+d) + ∫ x, b x ∂μ := by
  rw [compareAt,compareAt,← integral_add (comparison_int hf hg _) hi]
  apply integral_mono (comparison_int hp hq _) ((comparison_int hf hg _).add hi)
  intro x
  simp only [Pi.add_apply,Set.indicator,Set.mem_setOf_eq]
  split_ifs with ha h hl'
  · exact le_add_of_nonneg_right (hb x)
  · by_contra! hlt
    have h1 : b x < 1 := by linarith only [hlt]
    linarith only [ha,h,hl x h1,hu x h1]
  · exact add_nonneg zero_le_one (hb x)
  · exact add_nonneg le_rfl (hb x)

#print axioms XuGap.WardMassOrder.compareAt
#print axioms XuGap.WardMassOrder.comparison_int
#print axioms XuGap.WardMassOrder.comparison_error

end XuGap.WardMassOrder
