import XuGap.WardResolventHistory

/-!
# A sufficient local test using branch probabilities alone

The quantity in the sum is the squared derivative of the
conditional log probability in the physical squared-mass direction.
The one-sided cap applies only where the child has positive measure.
-/

noncomputable section
open MeasureTheory Set Function
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.WardResolvent

variable {n : ℕ} [NeZero n] (β m t : ℝ) {s : Set (Config n)}
    {J : Type*} [Fintype J] (r : J → Set (Config n))

theorem likelihood_step (e : Even n) (ht : 0 < t) {w v : ℝ}
    (hs : MeasurableSet s) (hr : ∀ i, MeasurableSet (r i))
    (hd : Pairwise (Disjoint on r)) (hu : ⋃ i, r i = s)
    (hw : ∀ i, budget β m t (r i) w)
    (hv : (∑ i, (shifted β m t n).real (r i) * remainder (-loss β m t s (r i))) ≤
      (shifted β m t n).real s * v) : budget β m t s (w+v) := by
  letI := shifted_probability β m t e ht
  rcases eq_or_lt_of_le (show 0 ≤ (shifted β m t n).real s from measureReal_nonneg) with h | h
  · exact price_null _ _ _ h.symm
  refine price_split _ _ _ r (integrable_read β m 1 t e ht)
    (read_price_integrable β m t e ht) hr hd hu hw (le_trans (le_of_eq ?_) hv)
  apply Finset.sum_congr rfl
  intro i _
  rcases eq_or_lt_of_le (show 0 ≤ (shifted β m t n).real (r i)
    from measureReal_nonneg) with hz | hz
  · rw [← hz,zero_mul,zero_mul]
  rw [loss_eq β m t e ht hs (hr i) h hz]

theorem fisher_step (e : Even n) (ht : 0 < t) {a w v : ℝ} (ha : 0 ≤ a)
    (hs : MeasurableSet s) (hr : ∀ i, MeasurableSet (r i))
    (hd : Pairwise (Disjoint on r)) (hu : ⋃ i, r i = s)
    (hw : ∀ i, budget β m t (r i) w)
    (hl : ∀ i, 0 < (shifted β m t n).real (r i) → -a ≤ loss β m t s (r i))
    (hv : (∑ i, (shifted β m t n).real (r i) * (loss β m t s (r i))^2) ≤
      (shifted β m t n).real s * v) :
    budget β m t s (w + Real.exp a / 2 * v) := by
  refine likelihood_step β m t r e ht hs hr hd hu hw ?_
  rw [mul_left_comm _ (Real.exp a / 2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ Real.exp a / 2))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases eq_or_lt_of_le (show 0 ≤ (shifted β m t n).real (r i)
    from measureReal_nonneg) with hz | hz
  · simp [← hz]
  have ho := one_sided ha (neg_le.mp (hl i hz))
  rw [neg_sq] at ho
  rw [mul_left_comm (Real.exp a / 2)]
  exact mul_le_mul_of_nonneg_left ho hz.le

#print axioms XuGap.WardResolvent.likelihood_step
#print axioms XuGap.WardResolvent.fisher_step

end XuGap.WardResolvent
