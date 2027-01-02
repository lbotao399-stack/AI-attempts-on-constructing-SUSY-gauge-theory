import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Annihilating powers below the order of a forward difference
-/

noncomputable section
namespace ExactContacts.Sampling

open Finset
variable {m j d : ℕ} {x : ℝ}

theorem lower_power (d : ℕ) :
    fwdDiff (1:ℝ) (fun x => x^d) =
      ∑ j ∈ range d, (d.choose j:ℝ) • (fun x : ℝ => x^j) := by
  funext x
  simp only [fwdDiff,add_pow,sum_range_succ,Nat.sub_self,pow_zero,mul_one,Nat.choose_self,
    Nat.cast_one,add_sub_cancel_right,sum_apply,Pi.smul_apply,smul_eq_mul,one_pow]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem killed (h : d < m) : (fwdDiff (1:ℝ))^[m] (fun x => x^d) = 0 := by
  induction m generalizing d with
  | zero => omega
  | succ m ih =>
    rw [Function.iterate_succ_apply,lower_power,fwdDiff_iter_finset_sum]
    refine Finset.sum_eq_zero fun j a => ?_
    rw [fwdDiff_iter_const_smul,ih (show j < m from
      (mem_range.mp a).trans_le (Nat.le_of_lt_succ h)),smul_zero]

end ExactContacts.Sampling
