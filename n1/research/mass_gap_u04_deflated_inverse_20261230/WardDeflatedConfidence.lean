import XuGap.WardDeflatedEstimator
import XuGap.WardDeflatedComparison

/-!
# A dimension-free error probability for a single draw of the sixteen columns
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

def overshoot (q : ℕ) (c : ℝ) :=
  ∑ p : Path I q, if totalThrough (levels A) q * c^8 < record A q p then
    probability A q p else 0

variable [Nonempty I]

theorem moment_tail (q : ℕ) (c : ℝ) :
    overshoot A q c * c^8 ≤ (q.factorial:ℝ) := by
  let a := totalThrough (levels A) q
  have ha : 0 < a := zero_lt_one.trans_le (through_lower _ (levels_nonneg A) q)
  apply le_of_mul_le_mul_left _ ha
  refine le_trans ?_ (mean_upper A q)
  rw [mul_comm a, mul_assoc,overshoot,Finset.sum_mul,meanProduct]
  apply Finset.sum_le_sum
  intro p _
  by_cases h : a * c^8 < record A q p
  · rw [if_pos h,mul_comm (c^8) a]
    exact mul_le_mul_of_nonneg_left h.le (probability_nn _ _ _)
  rw [if_neg h,zero_mul]
  exact mul_nonneg (probability_nn _ _ _) (record_pos _ _ _).le

theorem half_tail : overshoot A 16 51 < 1/2 := by
  have h := moment_tail A 16 51
  rw [show Nat.factorial 16 = 20922789888000 by decide] at h
  norm_num at h
  linarith

theorem path_interval (ha : ∀ i, 0 < levels A i) (b : ℝ) (q : ℕ)
    (p : Path I q) (c : ℝ) (hc : 0 ≤ c)
    (h : record (resolvent A b) q p ≤ totalThrough (levels (resolvent A b)) q * c^8) :
    reference A 2 q b ≤ estimate (resolvent A b) q p * pressure A 2 0 ∧
    estimate (resolvent A b) q p * pressure A 2 0 ≤ c * reference A 2 q b := by
  refine ⟨(rank_lower _ ha _ _).trans (mul_le_mul_of_nonneg_right
    (estimate_lower _ _ _) (pressure_nonneg _ _ _)),?_⟩
  apply point_upper _ ha _ _ hc
  rw [estimate_power,← through_inverse _ ha]
  exact h

#print axioms XuGap.WardDeflated.overshoot
#print axioms XuGap.WardDeflated.moment_tail
#print axioms XuGap.WardDeflated.half_tail
#print axioms XuGap.WardDeflated.path_interval

end XuGap.WardDeflated
