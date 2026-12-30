import XuGap.WardResolventResponse

/-!
# Centered responses on a finite partition

Null events are retained. Their individual baseline means are
defined by total division and always multiplied by zero mass.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators
open Function
namespace XuGap.WardResolvent

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → ℝ)

theorem average_mul (s : Set Ω) :
    μ.real s * average μ X s = ∫ x in s, X x ∂μ := by
  by_cases h : μ.real s = 0
  · have hz : μ s = 0 := (measureReal_eq_zero_iff (by finiteness)).mp h
    rw [h,zero_mul,Measure.restrict_eq_zero.mpr hz,integral_zero_measure]
  rw [average,mul_div_cancel₀ _ h]

def step (k : ℝ) (s r : Set Ω) :=
  k * (average μ X r - average μ X s)

variable {s : Set Ω} (r : J → Set Ω)

theorem step_mean (hi : Integrable X μ) (k : ℝ)
    (hr : ∀ i, MeasurableSet (r i)) (hd : Pairwise (Disjoint on r)) (hu : ⋃ i, r i = s) :
    (∑ i, μ.real (r i) * step μ X k s (r i)) = 0 := by
  simp only [step, mul_left_comm _ k, mul_sub, average_mul,
    ← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← measureReal_iUnion_fintype (μ := μ) hd hr,← integral_fintype_iUnion hr hd
      (fun _ => hi.integrableOn), hu, sub_self, mul_zero]

theorem sum_remainder (hi : Integrable X μ) (k : ℝ)
    (hr : ∀ i, MeasurableSet (r i)) (hd : Pairwise (Disjoint on r)) (hu : ⋃ i, r i = s) :
    (∑ i, μ.real (r i) * (Real.exp (-step μ X k s (r i)) - 1 + step μ X k s (r i))) =
      (∑ i, μ.real (r i) * Real.exp (-step μ X k s (r i))) - μ.real s := by
  simp only [mul_add,mul_sub,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    step_mean μ X r hi k hr hd hu,add_zero,← measureReal_iUnion_fintype (μ := μ) hd hr,hu]

#print axioms XuGap.WardResolvent.average_mul
#print axioms XuGap.WardResolvent.step
#print axioms XuGap.WardResolvent.step_mean
#print axioms XuGap.WardResolvent.sum_remainder

end XuGap.WardResolvent
