import Mathlib

/-! Normalize the exponential of one actual local cost. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}


structure Mark (Ω : Type*) where
  cost : Ω → ℝ
  cap : ℝ
  rate : ℝ

def raw (c : Mark Ω) (x : Ω) := Real.exp (c.rate * c.cost x)

def weight (c : Mark Ω) (x : Ω) := Real.exp (-(c.rate * c.cap)) * raw c x

def priced (μ : Measure Ω) (c : Mark Ω) (d : ℝ) :=
  0 ≤ c.rate ∧ Integrable (raw c) μ ∧
    (∫ x, raw c x ∂μ) ≤ Real.exp (c.rate * c.cap - d)

variable {c : Mark Ω} {d : ℝ}

omit [MeasurableSpace Ω] in
theorem weight_pos (c : Mark Ω) (x : Ω) : 0 < weight c x :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem weight_large (hc : priced μ c d) {x : Ω} (hx : c.cap < c.cost x) :
    1 ≤ weight c x := by
  unfold weight raw
  rw [← Real.exp_add, Real.one_le_exp_iff]
  linarith only [mul_le_mul_of_nonneg_left hx.le hc.1]

theorem weight_int (hc : priced μ c d) : Integrable (weight c) μ :=
  hc.2.1.const_mul _

theorem weight_bound (hc : priced μ c d) :
    (∫ x, weight c x ∂μ) ≤ Real.exp (-d) := by
  unfold weight
  rw [integral_const_mul]
  calc
    _ ≤ Real.exp (-(c.rate*c.cap)) * Real.exp (c.rate*c.cap - d) :=
      mul_le_mul_of_nonneg_left hc.2.2 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem price_of_log {l : ℝ} (hr : 0 ≤ c.rate)
    (hi : Integrable (raw c) μ) (he : (∫ x, raw c x ∂μ) ≤ Real.exp l)
    (hd : d + l ≤ c.rate * c.cap) : priced μ c d :=
  ⟨hr, hi, he.trans (Real.exp_le_exp.mpr (by linarith))⟩

#print axioms XuGap.LocalIndex.Mark
#print axioms XuGap.LocalIndex.raw
#print axioms XuGap.LocalIndex.weight
#print axioms XuGap.LocalIndex.priced
#print axioms XuGap.LocalIndex.weight_pos
#print axioms XuGap.LocalIndex.weight_large
#print axioms XuGap.LocalIndex.weight_int
#print axioms XuGap.LocalIndex.weight_bound
#print axioms XuGap.LocalIndex.price_of_log

end XuGap.LocalIndex
end
