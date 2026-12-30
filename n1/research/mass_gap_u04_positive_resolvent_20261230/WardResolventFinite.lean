import XuGap.WardResolventCell
import XuGap.WardResolventCancel

/-!
# A finite test for the physical comparison

The inputs are the probabilities and the first mass responses of at
most N+1 fixed Borel events. All probabilities are for one unmodified
positive mass, with its own normalization.
-/

noncomputable section
open MeasureTheory Set Function
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.Measured.Sea (total)
namespace XuGap.WardResolvent

variable {n : ℕ} [NeZero n] (β m t : ℝ)

def tally (n : ℕ) [NeZero n] :=
  ∑ i : Fin (slotCount n + 1), term β m t (bin (n := n) m t i)

theorem shares_total (e : Even n) (ht : 0 < t) :
    (∑ i : Fin (slotCount n + 1), share β m t (bin (n := n) m t i)) =
      deficit β m t n := by
  unfold share
  rw [← Finset.mul_sum,← integral_fintype_iUnion (bin_measurable _ _ ht)
    (bins_disjoint m t) (fun _ => (read_price_integrable β m t e ht).integrableOn),
    bins_cover _ _ ht,Measure.restrict_univ,← integral_const_mul,deficit]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun U => ?_
  dsimp only
  rw [mul_sub,sub_eq_add_neg,Real.exp_add]

theorem tally_bounds (e : Even n) (ht : 0 < t) :
    tally β m t n ≤ deficit β m t n ∧
      deficit β m t n ≤ Real.exp (1+t^2) * tally β m t n := by
  rw [← shares_total β m t e ht,tally,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun i _ => term_le _ _ _ e ht (bin_measurable _ _ ht i)),
    Finset.sum_le_sum (fun i _ => share_le _ _ _ e ht
      (bin_measurable m t ht i) (bin_budget m t β e ht i))⟩

theorem finite_test (A : ℝ) (e : Even n) (hm : 0 ≤ m) (hm' : m ≤ 1) (ht : 0 < t)
    (hz : 0 < total n β m) {b d : ℝ}
    (h : |residual β m t A n 0| ≤ b)
    (h' : |deriv (residual β m t A n) 0| ≤ d) :
    normalized β m 2 (bottom 1 t) n ≤
        cost (slotCount n) t * (Real.exp (b+d+(1+t^2)) * tally β m t n) ∧
      tally β m t n ≤ Real.exp (b+d) * normalized β m 2 (top t) n := by
  have hc := stable_test β m t A e hm hm' ht hz h h'
  have hs := tally_bounds β m t e ht
  rw [Real.exp_add (b+d),mul_assoc (Real.exp (b+d))]
  exact ⟨hc.1.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs.2 (Real.exp_pos _).le) (cost_pos _ _).le),
      hs.1.trans hc.2⟩

#print axioms XuGap.WardResolvent.tally
#print axioms XuGap.WardResolvent.shares_total
#print axioms XuGap.WardResolvent.tally_bounds
#print axioms XuGap.WardResolvent.finite_test

end XuGap.WardResolvent
