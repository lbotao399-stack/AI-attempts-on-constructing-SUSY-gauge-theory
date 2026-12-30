import XuGap.WardResolventTree
import XuGap.WardResolventBennett

/-!
# One-sided control of the centered price

A bound for the paid sum of exponential remainders suffices at
each partition. The conditional second moment criterion below
additionally uses a ceiling on losses, only on non-null children.
-/

noncomputable section
open MeasureTheory Set Function
open scoped BigOperators
namespace XuGap.WardResolvent

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → ℝ) (k : ℝ)
    {s : Set Ω} (r : J → Set Ω) {v w : ℝ}

theorem price_split (hi : Integrable X μ) (he : Integrable (fun x => Real.exp (-(k*X x))) μ)
    (hr : ∀ i, MeasurableSet (r i)) (hd : Pairwise (Disjoint on r)) (hu : ⋃ i, r i = s)
    (hw : ∀ i, price μ X k (r i) w)
    (hv : (∑ i, μ.real (r i) * remainder (-step μ X k s (r i))) ≤ μ.real s * v) :
    price μ X k s (w+v) := by
  simp only [remainder, sub_neg_eq_add] at hv
  rw [sum_remainder μ X r hi k hr hd hu] at hv
  have h : (∑ i, μ.real (r i) * Real.exp (-step μ X k s (r i))) ≤ μ.real s * Real.exp v := by
    have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp v)
      (show 0 ≤ μ.real s from measureReal_nonneg)
    linarith
  refine price_glue μ X k he r hr hd hu (fun _ => w) hw ?_
  simp only [sub_eq_add_neg,Real.exp_add,mul_left_comm _ (Real.exp w),← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

omit [IsFiniteMeasure μ] in
theorem sum_fisher (a : ℝ) (ha : 0 ≤ a)
    (hl : ∀ i, 0 < μ.real (r i) → -a ≤ step μ X k s (r i)) :
    (∑ i, μ.real (r i) * remainder (-step μ X k s (r i))) ≤
      (Real.exp a / 2) * ∑ i, μ.real (r i) * (step μ X k s (r i))^2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : μ.real (r i) = 0
  · simp [h]
  have ho := one_sided ha (neg_le.mp (hl i (lt_of_le_of_ne measureReal_nonneg (Ne.symm h))))
  rw [neg_sq] at ho
  rw [mul_left_comm (Real.exp a / 2)]
  exact mul_le_mul_of_nonneg_left ho measureReal_nonneg

#print axioms XuGap.WardResolvent.price_split
#print axioms XuGap.WardResolvent.sum_fisher

end XuGap.WardResolvent
