import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators
namespace NativeLoopCost

theorem active_row_price (c d m : ℝ) (htrace : c/2 ≤ 12*d)
    (hactive : d ≤ 2*m) : c/48 ≤ m := by linarith

theorem complete_hit_price (c h r K : ℝ) (hr : c/48 ≤ r)
    (hK : h^2*r ≤ 2*K) : h^2*c/96 ≤ K := by
  have hh := mul_le_mul_of_nonneg_left hr (sq_nonneg h)
  nlinarith

theorem charge_skew_row {ι : Type*} (I : Finset ι) (p row : ι → ℝ)
    (hp : ∀ i ∈ I, row i ≤ 2*p i) :
    (∑ i ∈ I, row i) ≤ 2*∑ i ∈ I,p i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hp

theorem tube_reserve (u E ε v c : ℝ) (hu : 0 ≤ u)
    (_hE : 0 ≤ E) (hv : 0 < v) (hc : 0 ≤ c)
    (hwidth : u ≤ ε/(8*v)) (hcount : E ≤ 4*v*c) :
    u*E ≤ ε*c/2 := by
  have h1 := mul_le_mul_of_nonneg_left hcount hu
  have h2 := (le_div_iff₀ (by positivity : 0 < 8*v)).1 hwidth
  have h3 := mul_le_mul_of_nonneg_right h2 hc
  nlinarith

theorem exponential_reserve (c ε : ℝ) (hc : 0 ≤ c) (he : 0 < ε) (k : ℕ) :
    c^k ≤ (k.factorial:ℝ)*(2/ε)^k * Real.exp (ε*c/2) := by
  have hx : 0 ≤ ε*c/2 := by positivity
  have h := Real.pow_div_factorial_le_exp (x:=ε*c/2) hx k
  have hf : 0 < (k.factorial:ℝ) := by positivity
  have h' := (div_le_iff₀ hf).1 h
  have h'' := mul_le_mul_of_nonneg_right h' (pow_nonneg (by positivity : 0 ≤ 2/ε) k)
  calc
    c^k = (ε*c/2)^k*(2/ε)^k := by
      rw [←mul_pow]
      congr 1
      field_simp
    _ ≤ _ := by
      convert h'' using 1; ring

theorem path_prefactor (E v c : ℝ) (k q : ℕ)
    (hE : 0 ≤ E) (hv : 0 ≤ v) (hc : 0 ≤ c)
    (h : E ≤ 4*v*c) :
    4*E^(k+2)*(v*c)^(q*k) ≤
      4^(k+3)*(v*c)^((q+1)*k+2) := by
  calc
    _ ≤ 4*(4*v*c)^(k+2)*(v*c)^(q*k) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hE h _) (by norm_num))
        (pow_nonneg (mul_nonneg hv hc) _)
    _ = _ := by
      rw [show 4*v*c = 4*(v*c) by ring, mul_pow, pow_succ' (4:ℝ) (k+2)]
      rw [show (q+1)*k+2 = (k+2)+q*k by simp only [Nat.add_mul, one_mul]; omega, pow_add]
      ring

#print axioms active_row_price
#print axioms complete_hit_price
#print axioms charge_skew_row
#print axioms tube_reserve
#print axioms exponential_reserve
#print axioms path_prefactor
end NativeLoopCost
