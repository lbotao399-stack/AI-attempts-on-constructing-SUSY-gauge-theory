import Mathlib.Data.Real.Irrational
import D4Bridge.SpinCharts

/-! A single complex diagonal value separates every pair of integral spin weights. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical

def spinFrequency : ℂ := Complex.exp (1 + (Real.sqrt 2 * Real.pi : ℝ) * Complex.I)

theorem frequency_ne : spinFrequency ≠ 0 := Complex.exp_ne_zero _

def torusWeight (a b : ℤ) (t : ℂ) : ℂ := t ^ a * (conj t) ^ b

theorem frequency_trivial (a b : ℤ) (h : torusWeight a b spinFrequency = 1) :
    a = 0 ∧ b = 0 := by
  rw [torusWeight,spinFrequency,← Complex.exp_conj,← Complex.exp_int_mul,
    ← Complex.exp_int_mul,← Complex.exp_add] at h
  obtain ⟨n,e⟩ := Complex.exp_eq_one_iff.mp h
  have r := congrArg Complex.re e
  have t := congrArg Complex.im e
  simp [Complex.mul_re,Complex.mul_im] at r t
  have ht : Real.sqrt 2 * ((a:ℝ) - b) = 2 * n := by
    apply mul_right_cancel₀ Real.pi_ne_zero
    linear_combination t
  have eq : a - b = 0 := by
    by_contra d
    apply (irrational_iff_ne_rational _).mp irrational_sqrt_two (2*n) (a-b)
    rw [eq_div_iff (by exact_mod_cast d)]
    push_cast
    exact ht
  have er : a + b = 0 := by exact_mod_cast r
  omega

theorem weight_unique {a b i j : ℤ}
    (h : torusWeight a b spinFrequency = torusWeight i j spinFrequency) :
    a = i ∧ b = j := by
  have h₀ : spinFrequency ≠ 0 := frequency_ne
  have h₁ : conj spinFrequency ≠ 0 := by simpa using h₀
  have e : torusWeight (a-i) (b-j) spinFrequency = 1 := by
    rw [torusWeight,zpow_sub₀ h₀,zpow_sub₀ h₁,div_mul_div_comm]
    exact (div_eq_one_iff_eq (mul_ne_zero (zpow_ne_zero _ h₀) (zpow_ne_zero _ h₁))).mpr h
  exact ⟨sub_eq_zero.mp (frequency_trivial _ _ e).1,sub_eq_zero.mp (frequency_trivial _ _ e).2⟩

#print axioms XuGap.NativeSchwartz.spinFrequency
#print axioms XuGap.NativeSchwartz.frequency_ne
#print axioms XuGap.NativeSchwartz.torusWeight
#print axioms XuGap.NativeSchwartz.frequency_trivial
#print axioms XuGap.NativeSchwartz.weight_unique
end XuGap.NativeSchwartz
