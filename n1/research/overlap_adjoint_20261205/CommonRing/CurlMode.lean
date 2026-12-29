import CommonRing.SphereKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Curl §4. Retain the free contraction coefficient, radial derivative and angular terms
separately. Detect the resulting class with two independent spinors. -/
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 1800000

structure CurlProfile where
  S : CurlSphere
  χ : ℝ → ℝ
  χ' : ℝ → ℝ
  R : ℝ
  centre : χ 0 = 1
  outside : χ R = 0
  derivative : ∀ x ∈ uIcc 0 R, HasDerivAt χ (χ' x) x
  integrable : IntervalIntegrable χ' volume 0 R
  c : ℂ
  wick : c ≠ 0

variable (T : CurlProfile)

def CurlProfile.mode (u w wb : Fin 2 → ℂ) (v : ℂ) (y : Fin 2 → ℂ) :=
  T.c * ((∫ t in (0:ℝ)..T.R, T.χ' t):ℝ) *
    (u 1 * T.S.expansion 0 v w y - u 0 * T.S.expansion 1 v w y) * wb 0 ^ 3

theorem CurlProfile.radial : (∫ t in (0:ℝ)..T.R, T.χ' t) = -1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt T.derivative T.integrable,
    T.outside,T.centre,zero_sub]

theorem CurlProfile.determinant (u w wb : Fin 2 → ℂ) (v : ℂ) (y : Fin 2 → ℂ) :
    T.mode u w wb v y = T.c * (u 1 * w 0 - u 0 * w 1) * wb 0 ^ 3 := by
  rw [CurlProfile.mode,T.radial,Complex.ofReal_neg,Complex.ofReal_one,
    T.S.expansion_eq,T.S.expansion_eq]
  ring

theorem CurlProfile.detect (v : ℂ) (y : Fin 2 → ℂ) :
    T.mode ![1,0] ![1,1] ![1,1] v y ≠ 0 := by
  rw [T.determinant]
  simpa using T.wick

#print axioms XuGap.NativeSchwartz.CurlProfile
#print axioms XuGap.NativeSchwartz.CurlProfile.mode
#print axioms XuGap.NativeSchwartz.CurlProfile.radial
#print axioms XuGap.NativeSchwartz.CurlProfile.determinant
#print axioms XuGap.NativeSchwartz.CurlProfile.detect
end XuGap.NativeSchwartz
