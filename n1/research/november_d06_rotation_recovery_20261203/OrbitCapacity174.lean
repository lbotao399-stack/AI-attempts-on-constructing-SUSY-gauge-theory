import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Finite consequences of the separate analytic link-orbit and capacity proofs. -/
namespace D06OrbitCapacity174
open Polynomial

theorem cleared_mode_degree (A B : ℚ[X]) (hA : A.natDegree ≤ 2) (hB : B.natDegree ≤ 2)
    (d k : ℕ) (h : k ≤ d) :
    (A^k * B^(d-k)).natDegree ≤ 2*d := by
  calc
    _ ≤ (A^k).natDegree + (B^(d-k)).natDegree := Polynomial.natDegree_mul_le
    _ ≤ k*A.natDegree + (d-k)*B.natDegree :=
      Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le
    _ ≤ k*2 + (d-k)*2 := Nat.add_le_add
      (Nat.mul_le_mul_left _ hA) (Nat.mul_le_mul_left _ hB)
    _ = _ := by rw [← Nat.add_mul, Nat.add_sub_of_le h, Nat.mul_comm]

theorem half_angle_clear (y : ℚ) :
    (1-y^2)^2 + (2*y)^2 = (1+y^2)^2 := by ring

theorem dyadic_capacity_cell (x k : ℚ) (hx : x ≠ 0) (hk : k ≠ 0) :
    (((2*x)^2-x^2)/2)*(1/(k*x))^2 = 3/(2*k^2) := by
  field_simp [hx,hk]
  ring

theorem two_sign_variance (a b : ℚ) (h : a+b=1) :
    (a+b) - (a-b)^2 = 4*a*b := by
  nlinarith [sq_nonneg (a+b-1)]

theorem finite_gap_test (g e s : ℚ) (hs : 0<s)
    (h : g*s ≤ e) : g ≤ e/s := (le_div_iff₀ hs).mpr h

theorem consecutive_opposite (f : ℕ → Bool) (n : ℕ)
    (h0 : f 0 = true) (hn : f n = false) :
    ∃ j < n, f j = true ∧ f (j+1) = false := by
  induction n with
  | zero => simp_all
  | succ n ih =>
    cases h : f n with
    | false =>
      obtain ⟨j, hj, h₁, h₂⟩ := ih h
      exact ⟨j, Nat.lt_trans hj (Nat.lt_succ_self n), h₁, h₂⟩
    | true => exact ⟨n, Nat.lt_succ_self n, h, hn⟩

#print axioms consecutive_opposite
#print axioms cleared_mode_degree
#print axioms half_angle_clear
#print axioms dyadic_capacity_cell
#print axioms two_sign_variance
#print axioms finite_gap_test
end D06OrbitCapacity174
