import XuGap.WardAdaptiveFlux
import XuGap.WardDefectReference

/-!
# A truncation at the effective count retains a fixed fraction
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardAdaptive

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (p : ℕ)

theorem first_moment {t : ℝ} (ht : 0 < t) :
    count A p t * (∑ u, monomial A p t u) =
      ∑ u : Finset I, monomial A p t u * (u.card:ℝ) := by
  have h := flux A p ht (show t^(2*p) = 1 * t^(2*p) by ring) (fun _ => 1)
  simpa using h

theorem below {q : ℕ} {t : ℝ} (ht : 0 < t) (hc : count A p t ≤ q) :
    ∑ u, monomial A p t u ≤ ((q:ℝ)+1) * retained A p q t := by
  let Z := ∑ u, monomial A p t u
  have hz : 0 ≤ Z := Finset.sum_nonneg fun i _ => monomial_nn _ _ _ _
  have h : ((q:ℝ)+1) * Z ≤
      count A p t * Z + ((q:ℝ)+1) * retained A p q t := by
    unfold Z
    rw [first_moment A p ht, retained, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    have hp := monomial_nn A p t u
    split
    · exact le_add_of_nonneg_left (mul_nonneg hp (by positivity))
    · rename_i h
      rw [mul_zero,add_zero,mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.lt_of_not_ge h : (q:ℝ)+1 ≤ u.card) hp
  change Z ≤ _
  linarith [mul_le_mul_of_nonneg_right hc hz]

#print axioms XuGap.WardAdaptive.first_moment
#print axioms XuGap.WardAdaptive.below

end XuGap.WardAdaptive
