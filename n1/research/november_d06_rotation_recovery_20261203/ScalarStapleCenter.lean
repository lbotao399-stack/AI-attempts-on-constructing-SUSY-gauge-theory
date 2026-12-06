import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Exp
set_option autoImplicit false
theorem staple_energy_split (s x : ℝ) :
    6-s*x=(6-s)+s*(1-x) := by ring
theorem weak_staple_deficit (s x tau : ℝ) (hs : 0 ≤ s)
    (hx : x ≤ 1) (h : s ≤ tau) : 6-tau ≤ 6-s*x := by
  have hm : s*x ≤ s := by simpa using mul_le_mul_of_nonneg_left hx hs
  linarith
theorem centered_force_square (x : ℝ) (hh : x ≤ 1) :
    (1-x)*(1-x^2) ≤ 2*(1-x)^2 := by
  have h : 0 ≤ (1-x)^2*(1-x) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hh)
  nlinarith only [h]
theorem shrinking_staple_exponent (beta : ℝ) (hb : beta ≠ 0) :
    beta*(6-1/beta)/2=3*beta-1/2 := by field_simp; ring
theorem centered_force_split (v vstar f chi : ℝ) :
    v*f-chi*(v-vstar)*f=chi*vstar*f+(1-chi)*v*f := by ring
#print axioms staple_energy_split
#print axioms weak_staple_deficit
#print axioms centered_force_square
#print axioms shrinking_staple_exponent
#print axioms centered_force_split
