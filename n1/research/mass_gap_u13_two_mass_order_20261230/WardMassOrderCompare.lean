import Mathlib.MeasureTheory.Integral.Prod
import XuGap.WardMassOrderSlot

/-!
# Ordered comparisons between two positive densities on one measure space
-/

noncomputable section
open MeasureTheory
namespace XuGap.WardMassOrder

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  {p q f : X → ℝ} {c : ℝ}

def event (f : X → ℝ) (c : ℝ) := {z : X × X | f z.2 ≤ f z.1 + c}

def hit (p q f : X → ℝ) (c : ℝ) :=
  (event f c).indicator (fun z => p z.1 * q z.2)

def crossing (μ : Measure X) (p q f : X → ℝ) (c : ℝ) :=
  ∫ z, hit p q f c z ∂μ.prod μ

omit [MeasurableSpace X] in
theorem hit_at (p q f : X → ℝ) (c : ℝ) (z : X × X) :
    hit p q f c z = if f z.2 ≤ f z.1 + c then p z.1 * q z.2 else 0 := by
  simp only [hit,event,Set.indicator,Set.mem_setOf_eq]

omit [SFinite μ] in
theorem hit_integrable (hp : Integrable p μ) (hq : Integrable q μ)
    (hf : Measurable f) (c : ℝ) : Integrable (hit p q f c) (μ.prod μ) :=
  (hp.mul_prod hq).indicator
    (measurableSet_le (hf.comp measurable_snd) ((hf.comp measurable_fst).add_const c))

omit [MeasurableSpace X] in
theorem hit_upper (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (f : X → ℝ) (c : ℝ)
    (z : X × X) : hit p q f c z ≤ Real.exp c *
      ((p z.1 * Real.exp (f z.1)) * (q z.2 * Real.exp (-f z.2))) := by
  have hn := mul_nonneg (hp z.1) (hq z.2)
  have he : Real.exp c * ((p z.1 * Real.exp (f z.1)) * (q z.2 * Real.exp (-f z.2))) =
      p z.1 * q z.2 * Real.exp (f z.1+c + -f z.2) := by
    rw [Real.exp_add,Real.exp_add]
    ring
  rw [he,hit_at]
  split
  · exact le_mul_of_one_le_right hn (Real.one_le_exp_iff.mpr (by linarith))
  · exact mul_nonneg hn (Real.exp_pos _).le

#print axioms XuGap.WardMassOrder.event
#print axioms XuGap.WardMassOrder.hit
#print axioms XuGap.WardMassOrder.crossing
#print axioms XuGap.WardMassOrder.hit_at
#print axioms XuGap.WardMassOrder.hit_integrable
#print axioms XuGap.WardMassOrder.hit_upper

end XuGap.WardMassOrder
