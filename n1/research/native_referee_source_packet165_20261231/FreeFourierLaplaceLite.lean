import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Exact last one-dimensional integral of the free mass-shell scalar
kernel. The preceding transverse polar coordinate integral yields
(2π/τ) exp(-τ |q|); no three-dimensional spherical change needed. -/
noncomputable section
open MeasureTheory Set

namespace LinearJets.RadialGaussian

def longitudinalHalfSum (τ r : ℝ) : ℂ :=
  (∫ q : ℝ in Ioi (0 : ℝ), Complex.exp ((-(τ : ℂ) - Complex.I*r) * q)) +
  (∫ q : ℝ in Iic (0 : ℝ), Complex.exp (((τ : ℂ) - Complex.I*r) * q))

theorem longitudinal_half_sum (τ r : ℝ) (hτ : 0 < τ) :
    longitudinalHalfSum τ r =
      (2*(τ : ℂ))/((τ : ℂ)^2+(r : ℂ)^2) := by
  have hp : (-(τ : ℂ) - Complex.I*r).re < 0 := by simp; linarith
  have hm : 0 < ((τ : ℂ) - Complex.I*r).re := by simpa using hτ
  unfold longitudinalHalfSum
  rw [integral_exp_mul_complex_Ioi hp 0,integral_exp_mul_complex_Iic hm 0]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  have a : (τ : ℂ)+Complex.I*r ≠ 0 := by
    intro e
    have z := congrArg Complex.re e
    simp at z
    linarith
  have b : (τ : ℂ)-Complex.I*r ≠ 0 := by
    intro e
    have z := congrArg Complex.re e
    simp at z
    linarith
  have hden : (τ : ℂ)^2+(r : ℂ)^2 ≠ 0 := by
    intro e
    have z := congrArg Complex.re e
    simp [pow_two,Complex.mul_re] at z
    nlinarith
  have negid : -(τ : ℂ)-Complex.I*r = -((τ : ℂ)+Complex.I*r) := by ring
  rw [negid,div_neg]
  simp only [neg_div,neg_neg]
  field_simp [a,b,hden]
  ring_nf
  simp [Complex.I_sq]

#print axioms LinearJets.RadialGaussian.longitudinal_half_sum
end LinearJets.RadialGaussian
