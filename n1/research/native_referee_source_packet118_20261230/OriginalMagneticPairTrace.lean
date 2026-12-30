import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace OriginalQuarter
open scoped BigOperators
/-- In a paired eigenframe of the first compression (two quaternionic
lines), the second compression need not be diagonal: only the four
diagonal entries enter the trace product. -/
noncomputable def pairedLower (a b : ℝ) (g : Fin 4→ℝ) : ℝ :=
  ((2*a+2*b)/2)*(∑ i,g i)/2 -
    (∑ i, (![a,a,b,b] : Fin 4→ℝ) i * g i)/2

theorem magnetic_pairtrace_formula (a b : ℝ) (g : Fin 4→ℝ) :
    pairedLower a b g = (a*(g 2+g 3)+b*(g 0+g 1))/2 := by
  simp [pairedLower,Fin.sum_univ_four]
  ring

theorem magnetic_pairtrace_lower (a b lf lg : ℝ) (g : Fin 4→ℝ)
    (hf : 0≤lf) (hg : 0≤lg) (ha : lf≤a) (hb : lf≤b)
    (h : ∀ i, lg≤g i) :
    2*lf*lg ≤ pairedLower a b g := by
  rw [magnetic_pairtrace_formula]
  have h01 : 2*lg ≤ g 0+g 1 := by linarith [h 0,h 1]
  have h23 : 2*lg ≤ g 2+g 3 := by linarith [h 2,h 3]
  have A : lf*(2*lg) ≤ a*(g 2+g 3) := by
    exact (mul_le_mul_of_nonneg_right ha (by linarith)).trans
      (mul_le_mul_of_nonneg_left h23 (hf.trans ha))
  have B : lf*(2*lg) ≤ b*(g 0+g 1) := by
    exact (mul_le_mul_of_nonneg_right hb (by linarith)).trans
      (mul_le_mul_of_nonneg_left h01 (hf.trans hb))
  linarith

/-- One quaternionic line gives exact zero after subtracting the trace
product, explaining the cancellation of the r=2 leading term. -/
theorem magnetic_one_line_trace_zero (a b : ℝ) :
    (2*a/2)*(2*b/2)-(2*(a*b)/2)=0 := by ring

#print axioms magnetic_pairtrace_formula
#print axioms magnetic_pairtrace_lower
#print axioms magnetic_one_line_trace_zero
end OriginalQuarter
