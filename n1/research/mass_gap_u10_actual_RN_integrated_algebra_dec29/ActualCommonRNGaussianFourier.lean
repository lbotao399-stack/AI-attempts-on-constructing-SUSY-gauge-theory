import XuGap.ActualCommonRNSpectralGaussianCut
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
noncomputable section
open MeasureTheory
namespace XuGap

def actualGaussianB (n:ℕ):ℂ:=1/(4*((n:ℂ)+1))
def actualGaussianC (n:ℕ):ℂ:=((Real.pi:ℂ)/actualGaussianB n)^(1/2:ℂ)
def actualGaussianTimeWeight (n:ℕ) (t:ℝ):ℂ:=
  (actualGaussianC n)⁻¹*Complex.exp (-actualGaussianB n*(t:ℂ)^2)

theorem actualGaussianB_re (n:ℕ):0<(actualGaussianB n).re:=by
  have hb:actualGaussianB n=((1/(4*((n:ℝ)+1)) : ℝ):ℂ):=by
    unfold actualGaussianB
    push_cast
    rfl
  rw [hb,Complex.ofReal_re]
  positivity

theorem actualGaussianC_ne (n:ℕ):actualGaussianC n≠0:=by
  apply Complex.cpow_ne_zero_iff.mpr
  left
  apply div_ne_zero
  · exact_mod_cast Real.pi_ne_zero
  · intro h
    have hh:=actualGaussianB_re n
    rw [h,Complex.zero_re] at hh
    exact lt_irrefl _ hh

/-- Exact normalized Fourier multiplier of the original time wave;
no numerical Gaussian integration or independent spectral reader. -/
theorem actualGaussianTimeWeight_fourier (n:ℕ) (p:ℝ):
    ∫ t:ℝ,actualGaussianTimeWeight n t * Complex.exp (Complex.I*(p:ℂ)*(t:ℂ))=
      Complex.exp (-((n:ℂ)+1)*(p:ℂ)^2):=by
  unfold actualGaussianTimeWeight
  have heq:(fun t:ℝ=>(actualGaussianC n)⁻¹*Complex.exp (-actualGaussianB n*(t:ℂ)^2)*Complex.exp (Complex.I*(p:ℂ)*(t:ℂ)))=
      fun t:ℝ=>(actualGaussianC n)⁻¹*(Complex.exp (Complex.I*(p:ℂ)*(t:ℂ))*Complex.exp (-actualGaussianB n*(t:ℂ)^2)):=by
    funext t; ring
  rw [heq]
  rw [integral_const_mul,fourierIntegral_gaussian (actualGaussianB_re n)]
  change (actualGaussianC n)⁻¹*(actualGaussianC n*Complex.exp (-(p:ℂ)^2/(4*actualGaussianB n)))=_
  rw [←mul_assoc,inv_mul_cancel₀ (actualGaussianC_ne n),one_mul]
  congr 1
  have hn:((n:ℂ)+1)≠0:=by exact_mod_cast (show (n:ℝ)+1≠0 by positivity)
  unfold actualGaussianB
  field_simp
  ring

#print axioms XuGap.actualGaussianB_re
#print axioms XuGap.actualGaussianTimeWeight_fourier
end XuGap
