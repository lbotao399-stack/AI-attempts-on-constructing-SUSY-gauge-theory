import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace ArbitraryComponentJointCore
open scoped BigOperators

theorem shell_exponent (c1 c2 tau : ℝ)
    (h : tau * (c1+c2) ≤ c1/2) :
    tau*c2 - (1-tau)*c1 ≤ -c1/2 := by linarith

theorem min_product_power (x a b : ℝ) (n : ℕ)
    (hx : 0 ≤ x) (ha : x ≤ a) (hb : x ≤ b) :
    x^(n+1) ≤ a*b^n := by
  rw [pow_succ, mul_comm]
  exact mul_le_mul ha (pow_le_pow_left₀ hx hb n) (pow_nonneg hx _) (hx.trans ha)

theorem normalize_fourth (s p t : ℝ) (h : t^4=p) :
    (s*t)^4=s^3*(s*p) := by
  rw [mul_pow,h]; ring

theorem shift_square_charge (u R C : ℝ) (n : ℕ)
    (h : u≤ 4*C*R^2*n) : u/2 ≤ 2*C*R^2*n := by linarith

theorem per_base_exp (e : ℝ) (N n m : ℕ)
    (he : 0 ≤ e) (h : N≤n*m) :
    Real.exp (e*N) ≤ (Real.exp (e*n))^m := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hc : (N:ℝ)≤(n:ℝ)*(m:ℝ) := by exact_mod_cast h
  calc
    _ ≤ e*((n:ℝ)*(m:ℝ)) := mul_le_mul_of_nonneg_left hc he
    _ = _ := by ring

theorem shell_subset_sum {X : Type*} [DecidableEq X] (S : Finset X) (w : ℝ) :
    (∑ J ∈ S.powerset, ∏ _i ∈ J, w) = (1+w)^S.card := by
  have h := Finset.prod_one_add (R := ℝ) (f := fun _ : X => w) S
  rw [Finset.prod_const] at h
  exact h.symm

theorem long_block_charge {X : Type*} (I : Finset X) (A B : ℝ)
    (price : X → ℝ)
    (h : ∀ i ∈ I, price i ≤ B*A^(I.card-1)) :
    (∑ i ∈ I, price i) ≤ I.card * B*A^(I.card-1) := by
  calc
    _ ≤ ∑ _i ∈ I, B*A^(I.card-1) := Finset.sum_le_sum h
    _ = _ := by simp [nsmul_eq_mul]; ring

#print axioms shell_exponent
#print axioms min_product_power
#print axioms normalize_fourth
#print axioms shift_square_charge
#print axioms per_base_exp
#print axioms shell_subset_sum
#print axioms long_block_charge
end ArbitraryComponentJointCore
