import ExactContacts.CentralNodes
import Mathlib.Algebra.BigOperators.Field

/-!
# An exact formula for the constant coefficient with the central node removed
-/

noncomputable section
namespace ExactContacts.Sampling

open Finset
variable {m j d : ℕ} {x : ℝ}

theorem cancelled (h : d < m) :
    ∑ j ∈ range (2*m+1), coeff m j * node m j ^ d = 0 := by
  have a := congrFun (killed (Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 2))) (-(m:ℝ))
  rw [fwdDiff_iter_eq_sum_shift] at a
  simp only [zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,
    nsmul_eq_mul,mul_one,Pi.zero_apply] at a
  apply Eq.trans _ (show (0:ℝ) / (m:ℝ)^(2*d) = 0 from zero_div _)
  rw [← a,Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [node,←pow_mul,div_pow,mul_div_assoc',coeff,sub_eq_neg_add]

theorem quadrature (h : d < m) :
    ∑ j ∈ nodes m, weight m j * node m j ^ d = (0:ℝ)^d := by
  have b := sum_erase_add (range (2*m+1)) (fun j => coeff m j * node m j ^ d)
    (mem_range.mpr (by omega : m < 2*m+1))
  dsimp only at b
  rw [cancelled h,show node m m = 0 by simp [node]] at b
  have a : (∑ j ∈ nodes m, coeff m j * node m j ^ d) = -(coeff m m * (0:ℝ)^d) :=
    eq_neg_of_add_eq_zero_left b
  simp only [weight,div_mul_eq_mul_div,neg_mul,← Finset.sum_div,Finset.sum_neg_distrib]
  rw [a,neg_neg,mul_div_cancel_left₀ _ (center _)]

end ExactContacts.Sampling
