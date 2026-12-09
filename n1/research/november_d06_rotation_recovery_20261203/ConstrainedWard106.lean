import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open scoped BigOperators
namespace ConstrainedWard106

/-- Exact event/complement cancellation, before any division. -/
theorem eventCancel (g bad z p : ℝ)
    (h : g+bad=0) (hg : g=p*z) (hp : 0<p) :
    z= -bad/p := by
  apply (eq_div_iff hp.ne').2
  linarith [mul_comm p z]

/-- The bounded projected defect estimate: a second moment is bounded
by a sup bound times the absolute first moment, no minimum conditional
probability. -/
theorem finiteProjectedSquare {I : Type*} (s : Finset I) (w z : I → ℝ)
    (M L : ℝ) (hw : ∀ i∈s,0≤w i) (hz : ∀ i∈s,|z i|≤M)
    (hL : ∑ i∈s, w i*|z i|≤L) (hM : 0≤M) :
    ∑ i∈s,w i*(z i)^2 ≤ M*L := by
  calc
    ∑ i∈s,w i*(z i)^2
      ≤ ∑ i∈s,w i*(M*|z i|) := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hw i hi)
      rw [← sq_abs]
      have hh := mul_le_mul_of_nonneg_right (hz i hi) (abs_nonneg (z i))
      nlinarith [hh]
    _ = M*(∑ i∈s,w i*|z i|) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ M*L := mul_le_mul_of_nonneg_left hL hM

/-- Exact full two-covariance expansion; the cross terms cannot drop. -/
theorem pairedResidual (d s e t : ℝ) :
    (d+s)*(e+t)-d*e = d*t+s*e+s*t := by ring

theorem powerPrices :
    (4:ℤ)-6*4= -20 ∧ (6:ℤ)-20= -14 ∧ (4:ℤ)-20= -16 ∧
    (6:ℤ)-10= -4 ∧ (1:ℤ)+3-10= -6 ∧ (1:ℤ)+3-9= -5 := by norm_num

theorem interpolationExponents (p : ℚ) (hp : p>2) :
    ((p-2)/(2*(p-1)))*(1-1/p) = 1/2-1/p ∧
    ((p-2)/(2*(p-1))) + p/(2*(p-1))/p = 1/2 := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p-1 ≠ 0 := by linarith
  constructor <;> field_simp; ring

#print axioms eventCancel
#print axioms finiteProjectedSquare
#print axioms pairedResidual
#print axioms powerPrices
#print axioms interpolationExponents
end ConstrainedWard106
