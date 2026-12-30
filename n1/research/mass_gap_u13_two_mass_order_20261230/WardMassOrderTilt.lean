import XuGap.WardMassOrderRay

/-!
# A finite row at two neighboring squared masses
-/

noncomputable section
open scoped BigOperators
open XuGap.WardResolvent
namespace XuGap.WardMassOrder

variable {I : Type*}

def bend (v a : ℝ) := a + rising v a
def fraction (v a : ℝ) := rising v a / bend v a
def step (v h : ℝ) := (1+h)*v

theorem bend_pos {v a : ℝ} (hv : 0 < v) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    0 < bend v a := by
  rcases lt_or_eq_of_le ha with ha | ha
  · exact add_pos_of_pos_of_nonneg ha (mul_nonneg hv.le (sub_nonneg.mpr ha'))
  · simp [bend, rising, ← ha, hv]

theorem fraction_mem {v a : ℝ} (hv : 0 < v) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    0 ≤ fraction v a ∧ fraction v a ≤ 1 := by
  have hb := bend_pos hv ha ha'
  refine ⟨div_nonneg (mul_nonneg hv.le (sub_nonneg.mpr ha')) hb.le,
    (div_le_one hb).mpr ?_⟩
  exact le_add_of_nonneg_left ha

theorem fraction_zero {v : ℝ} (hv : 0 < v) : fraction v 0 = 1 := by
  simp [fraction,bend,rising,hv.ne']

theorem single_step {v a : ℝ} (hv : 0 < v) (ha : 0 ≤ a) (ha' : a ≤ 1) (h : ℝ) :
    bend (step v h) a = bend v a * (1 + h * fraction v a) := by
  have hb := (bend_pos hv ha ha').ne'
  rw [fraction, mul_add, mul_left_comm (bend v a) h,
    mul_div_cancel₀ _ hb]
  unfold step bend rising
  ring

def tilt (a : I → ℝ) (v h : ℝ) (i : I) := h * fraction v (a i)

theorem tilt_neg (a : I → ℝ) (v h : ℝ) : tilt a v (-h) = -tilt a v h := by
  ext i
  simp [tilt]

theorem tilt_cap {a : I → ℝ} {v h : ℝ} (hv : 0 < v) (hh : |h| ≤ 1/2)
    (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1) (i : I) :
    |tilt a v h i| ≤ 1/2 := by
  obtain ⟨hp,hu⟩ := fraction_mem hv (ha i) (ha' i)
  rw [tilt,abs_mul,abs_of_nonneg hp]
  exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans hh

#print axioms XuGap.WardMassOrder.bend
#print axioms XuGap.WardMassOrder.fraction
#print axioms XuGap.WardMassOrder.step
#print axioms XuGap.WardMassOrder.bend_pos
#print axioms XuGap.WardMassOrder.fraction_mem
#print axioms XuGap.WardMassOrder.fraction_zero
#print axioms XuGap.WardMassOrder.single_step
#print axioms XuGap.WardMassOrder.tilt
#print axioms XuGap.WardMassOrder.tilt_neg
#print axioms XuGap.WardMassOrder.tilt_cap

end XuGap.WardMassOrder
