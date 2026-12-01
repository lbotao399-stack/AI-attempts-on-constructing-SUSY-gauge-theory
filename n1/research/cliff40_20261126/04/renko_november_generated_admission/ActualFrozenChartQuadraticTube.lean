import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace ActualFrozenChartQuadraticTube

theorem centered_trace_algebra {R : Type*} [Ring R] (e q : R) :
    (e-1)*q = (e-1)+(e-1)*(q-1) := by rw [mul_sub,mul_one]; abel

theorem nilpotent_probe {R : Type*} [CommRing R] (u a b : R) (hu : u*u=0) :
    (1+u*a)*(1+u*b)=1+u*(a+b) := by
  calc
    _ = 1+u*(a+b)+(u*u)*a*b := by ring
    _ = _ := by simp [hu]

theorem quotient_probe {R : Type*} [Field R] (a b : R) (ha : a ≠ 0) :
    (a+b)/a = 1+b/a := by field_simp

theorem nonzero_exp (x : ℝ) : Real.exp x ≠ 0 := (Real.exp_pos x).ne'

theorem marker_expense {r t e : ℝ} (ht : 0 < t) (h : t*r ≤ e) :
    r ≤ e/t := (le_div_iff₀ ht).mpr (by simpa [mul_comm] using h)

theorem radius_expense (r s q : ℝ) (h₁ : r ≤ q/3)
    (h₂ : s ≤ q/3) : r+s ≤ 2*q/3 := by linarith

#print axioms centered_trace_algebra
#print axioms nilpotent_probe
#print axioms quotient_probe
#print axioms nonzero_exp
#print axioms marker_expense
#print axioms radius_expense

end ActualFrozenChartQuadraticTube
