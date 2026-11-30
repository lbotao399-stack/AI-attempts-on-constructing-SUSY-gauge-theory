import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace GrowingHermitePortFee

theorem max_le_product {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a : ι → ℝ) (ha : ∀ i ∈ S, 0 ≤ a i) {j : ι} (hj : j ∈ S) :
    1 + a j ≤ ∏ i ∈ S, (1 + a i) := by
  classical
  have hu : 1 ≤ ∏ i ∈ S.erase j, (1 + a i) := by
    calc
      1 = ∏ _i ∈ S.erase j, (1:ℝ) := by simp
      _ ≤ ∏ i ∈ S.erase j, (1 + a i) := by
        apply Finset.prod_le_prod₀
        · intro i hi; norm_num
        · intro i hi
          have h := ha i (Finset.mem_of_mem_erase hi)
          linarith
  calc
    1 + a j = (1 + a j) * 1 := by ring
    _ ≤ (1 + a j) * ∏ i ∈ S.erase j, (1 + a i) := by
      exact mul_le_mul_of_nonneg_left hu (by linarith [ha j hj])
    _ = ∏ i ∈ S, (1 + a i) := by
      rw [mul_comm]
      exact Finset.prod_erase_mul S (fun i => 1 + a i) hj

theorem log_tail (h u y : ℝ) (hh : 0 ≤ h) (hu : h ≤ Real.exp u)
    (hy : 2*u ≤ y) :
    Real.log (1 + h * Real.exp (-y)) ≤ Real.exp (-y/2) := by
  have hp : 0 < 1 + h * Real.exp (-y) := by positivity
  calc
    Real.log (1 + h * Real.exp (-y)) ≤ 1 + h * Real.exp (-y) - 1 :=
      Real.log_le_sub_one_of_pos hp
    _ = h * Real.exp (-y) := by ring
    _ ≤ Real.exp u * Real.exp (-y) := mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le
    _ = Real.exp (u - y) := by rw [← Real.exp_add]; congr 1
    _ ≤ Real.exp (-y/2) := Real.exp_le_exp.mpr (by linarith)

theorem finite_radius_scale {ι : Type*} (S : Finset ι)
    (a : ι → ℝ) (ha : ∀ i ∈ S, 0 ≤ a i) (H : ℝ) (hH : 1 ≤ H) :
    ∏ i ∈ S, (1 + H*a i) ≤ H^S.card * ∏ i ∈ S, (1+a i) := by
  classical
  calc
    ∏ i ∈ S, (1 + H*a i) ≤ ∏ i ∈ S, (H*(1+a i)) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        exact add_nonneg zero_le_one (mul_nonneg (by linarith) (ha i hi))
      · intro i hi
        nlinarith
    _ = H^S.card * ∏ i ∈ S, (1+a i) := by rw [Finset.prod_mul_distrib, Finset.prod_const]

#print axioms GrowingHermitePortFee.max_le_product
#print axioms GrowingHermitePortFee.log_tail
#print axioms GrowingHermitePortFee.finite_radius_scale
end GrowingHermitePortFee
