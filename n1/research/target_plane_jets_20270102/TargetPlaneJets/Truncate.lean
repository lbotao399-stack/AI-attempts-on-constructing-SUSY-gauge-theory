import TargetPlaneJets.Leibniz

/-! Taylor budgets are integers. Negative budgets have no degree zero term. -/

namespace TargetPlaneJets
noncomputable section
open scoped ContDiff
open Finset
variable {d r : ℕ}
def through (h : ℤ) (w : ℕ → ℂ) := ∑ i ∈ range (h+1).toNat, w i

theorem negative {h : ℤ} (r : h < 0) (w : ℕ → ℂ) : through h w = 0 := by
  simp [through,show (h+1).toNat = 0 by omega]

theorem reindex (h : ℤ) (k : ℕ) (w : ℕ → ℂ) (z : ℂ) :
    through h (fun i => z * (if k ≤ i then w (i-k) else 0)) =
    z * through (h-k) w := by
  by_cases t : h < (k:ℤ)
  · rw [negative (sub_neg.mpr t),mul_zero,through]
    exact sum_eq_zero fun i hi => by
      rw [mem_range] at hi
      rw [if_neg (show ¬ k ≤ i by omega),mul_zero]
  · rw [through,through,show (h+1).toNat = k+(h-k+1).toNat by omega,sum_range_add]
    rw [sum_eq_zero (s:=range k) (by
          intro j hj
          rw [mem_range] at hj
          rw [if_neg (not_le.mpr hj),mul_zero]),zero_add,mul_sum]
    exact sum_congr rfl fun i _ => by rw [if_pos (Nat.le_add_right k i),Nat.add_sub_cancel_left]

theorem fixed_degree (h : ℤ) (k : ℕ) (z : ℂ) {g : ℝ → ℂ} (s : ContDiff ℝ ∞ g) :
    through h (fun i => coefficient i (fun t => z * (monomial k * g) t)) =
    z * through (h-k) (fun i => coefficient i g) := by
  rw [← reindex h k]
  refine sum_congr rfl fun i _ => ?_
  have v := contDiff_infty.mp s i
  exact (scalar i z (g:=monomial k * g) ((monomial_regular k i).mul v)).trans
    (congrArg (z * ·) (shift_coefficient i k v))

end
end TargetPlaneJets

#print axioms TargetPlaneJets.through
#print axioms TargetPlaneJets.negative
#print axioms TargetPlaneJets.reindex
#print axioms TargetPlaneJets.fixed_degree
