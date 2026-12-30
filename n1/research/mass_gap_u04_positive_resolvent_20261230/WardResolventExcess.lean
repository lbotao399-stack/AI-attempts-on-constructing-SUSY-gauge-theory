import XuGap.WardResolventFisher

/-!
# Linear cost for positive excess response

An arbitrarily large increase of a small branch probability need
not be squared. This matters on events that have zero massless
density. No upper bound is imposed on the excess itself.
-/

noncomputable section
open MeasureTheory Set Function
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.WardResolvent

theorem remainder_add {x z : ℝ} (hz : 0 ≤ z) :
    remainder (-(x+z)) ≤ remainder (-x) + z := by
  have h := Real.exp_le_exp.mpr (show -(x+z) ≤ -x by linarith)
  unfold remainder
  linarith

theorem remainder_regular {x z a : ℝ} (ha : 0 ≤ a) (hx : |x| ≤ a) (hz : 0 ≤ z) :
    remainder (-(x+z)) ≤ Real.exp a / 2 * a^2 + z := by
  apply (remainder_add hz).trans
  have h := one_sided ha ((neg_le_abs x).trans hx)
  rw [neg_sq] at h
  have h₂ : x^2 ≤ a^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  exact add_le_add_right (h.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))) _

variable {n : ℕ} [NeZero n] (β m t : ℝ) {s : Set (Config n)}
    {J : Type*} [Fintype J] (r : J → Set (Config n))

theorem excess_step (e : Even n) (ht : 0 < t) {a w v : ℝ} (ha : 0 ≤ a)
    (hs : MeasurableSet s) (hr : ∀ i, MeasurableSet (r i))
    (hd : Pairwise (Disjoint on r)) (hu : ⋃ i, r i = s)
    (hw : ∀ i, budget β m t (r i) w)
    (z : J → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hf : ∀ i, 0 < (shifted β m t n).real (r i) → |loss β m t s (r i) - z i| ≤ a)
    (hv : (∑ i, (shifted β m t n).real (r i) * z i) ≤ (shifted β m t n).real s * v) :
    budget β m t s (w + (Real.exp a / 2 * a^2 + v)) := by
  letI := shifted_probability β m t e ht
  refine likelihood_step β m t r e ht hs hr hd hu hw ?_
  let μ := shifted β m t n
  let C := Real.exp a / 2 * a^2
  have hb (i : J) :
      μ.real (r i) * remainder (-loss β m t s (r i)) ≤ μ.real (r i) * (C + z i) := by
    rcases eq_or_lt_of_le (show 0 ≤ μ.real (r i) from measureReal_nonneg) with h | h
    · rw [← h,zero_mul,zero_mul]
    have hx := remainder_regular ha (hf i h) (hz i)
    rw [sub_add_cancel] at hx
    exact mul_le_mul_of_nonneg_left hx h.le
  apply (Finset.sum_le_sum (fun i _ => hb i)).trans
  rw [mul_add]
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,
    ← measureReal_iUnion_fintype (μ := μ) hd hr,hu]
  exact add_le_add le_rfl hv

#print axioms XuGap.WardResolvent.remainder_add
#print axioms XuGap.WardResolvent.remainder_regular
#print axioms XuGap.WardResolvent.excess_step

end XuGap.WardResolvent
