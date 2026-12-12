import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Finite algebra checks behind the gauge quotient; no angular covariance. -/
namespace D06GaugeFejer175

/-- Ordered values and first derivatives under the T recurrence at 1. -/
def chebyJetsAtOne : ℕ → ((ℚ × ℚ) × (ℚ × ℚ))
  | 0 => ((1,0),(1,1))
  | n+1 =>
    let (a,b) := chebyJetsAtOne n
    (b,(2*b.1-a.1,2*b.1+2*b.2-a.2))

theorem cheby_jet_at_one (n : ℕ) :
    chebyJetsAtOne n = ((1,(n : ℚ)^2),(1,((n : ℚ)+1)^2)) := by
  induction n with
  | zero => norm_num [chebyJetsAtOne]
  | succ n ih =>
    simp only [chebyJetsAtOne, ih, Nat.cast_succ]
    congr 3 <;> ring

theorem fejer_defect_sq (x p C y : ℚ)
    (hx : 0 ≤ x) (hp : 0 ≤ p) (h1 : p ≤ 1)
    (hf : x*p ≤ C*y) :
    x*p^2 ≤ C*y := by
  calc
    _ = (x*p)*p := by ring
    _ ≤ (x*p)*1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hx hp)
    _ = x*p := mul_one _
    _ ≤ C*y := hf

theorem intertwine_incidence {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (D : Matrix α β ℚ) (Q : Matrix β α ℚ) (k : ℕ) :
    D * (Q*D)^k = (D*Q)^k * D := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,← Matrix.mul_assoc,ih]
    calc
      _ = (D*Q)^k * (D * (Q*D)) := Matrix.mul_assoc _ _ _
      _ = (D*Q)^k * ((D*Q)*D) := by rw [Matrix.mul_assoc D Q D]
      _ = _ := (Matrix.mul_assoc _ _ _).symm

theorem horizontal_sq (y z inner : ℚ) (h : inner=0) :
    y-2*inner+z = y+z := by rw [h]; ring

theorem constant_axis_gauge_div (a b c t : ℚ) :
    a*(b*c-c*b) + b*(c*a-a*c) + c*(a*b-b*a) + t-t=0 := by ring

theorem square_anticommute {R : Type*} [Ring R]
    (B T : R) (h : B*T+T*B=0) :
    (B+T)^2=B^2+T^2 := by
  simp only [pow_two]
  calc
    _ = B*B + (B*T+T*B) + T*T := by simp [add_mul,mul_add,add_assoc,add_left_comm]
    _ = _ := by rw [h,add_zero]

#print axioms square_anticommute
#print axioms cheby_jet_at_one
#print axioms fejer_defect_sq
#print axioms intertwine_incidence
#print axioms horizontal_sq
#print axioms constant_axis_gauge_div
end D06GaugeFejer175
