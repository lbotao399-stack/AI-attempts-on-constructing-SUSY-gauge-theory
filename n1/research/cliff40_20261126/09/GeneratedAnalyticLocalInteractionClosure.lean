import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace GeneratedAnalyticLocalInteractionClosure
open scoped BigOperators

theorem body_ratio_cancel (z r u v bu bv : ℝ)
    (hz : z ≠ 0) (hr : r ≠ 0) (hu : u ≠ 0)
    (hbu : bu ≠ 0) (hbv : bv ≠ 0) :
    ((z*r*v)/(z*bv))/((z*r*u)/(z*bu)) = (v*bu)/(u*bv) := by
  field_simp

theorem marked_diff (u v a b : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    b/v-a/u=(b-a)/v + a*(u-v)/(u*v) := by
  field_simp
  ring

theorem product_diff_step (X a d : ℝ) (hd : d≤X-1) :
    d+a*X ≤ X*(1+a)-1 := by nlinarith

theorem product_exp_bound {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ S, 0≤a i) :
    (∏ i ∈ S, (1+a i)) ≤ Real.exp (∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Real.exp_add]
    have ha0 := ha i (Finset.mem_insert_self i S)
    have hs : ∀ j ∈ S, 0 ≤ a j := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have ht := ih hs
    have h1 : 1+a i ≤ Real.exp (a i) := by simpa [add_comm] using Real.add_one_le_exp (a i)
    calc
      _ ≤ (1+a i)*Real.exp (∑ j ∈ S, a j) := mul_le_mul_of_nonneg_left ht (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

theorem side_gap (c e R d n C : ℝ)
    (h : C*n*d^2 ≤ c*e^2*R^2/2) :
    c*e^2*R^2-C*n*d^2 ≥ c*e^2*R^2/2 := by linarith

theorem unmarked_margin (u d : ℝ) (hu : |u-1|≤1/4) (hd : |d|≤1/4) :
    |u+d-1|≤1/2 := by
  have h := abs_add_le (u-1) d
  rw [show u+d-1=(u-1)+d by ring]
  linarith

theorem marked_rate :
    (-131/100:ℚ)+2*(1/1000:ℚ) = -1308/1000 ∧
    (-1308/1000:ℚ)< -11/10 ∧
    (1/1000:ℚ)<3/1000 ∧ (3/1000:ℚ)<1/200 := by norm_num

#print axioms body_ratio_cancel
#print axioms marked_diff
#print axioms product_diff_step
#print axioms product_exp_bound
#print axioms side_gap
#print axioms unmarked_margin
#print axioms marked_rate
end GeneratedAnalyticLocalInteractionClosure
