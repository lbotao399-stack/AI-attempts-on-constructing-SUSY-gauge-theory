import XuGap.OriginalNativeDirectionalRoster944
import XuGap.OriginalNativeBondCovariance944
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
namespace XuGap
noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (SU2 fundamental traceReal gaugeHaar)
set_option maxHeartbeats 1500000

theorem originalNativeHaarInv944:Measure.IsInvInvariant gaugeHaar:=by
  constructor
  letI:=originalNativeHaarRight944
  let μ:=gaugeHaar.inv
  letI:IsProbabilityMeasure μ:=isProbabilityMeasure_map measurable_inv.aemeasurable
  letI:Measure.IsMulLeftInvariant μ:=by dsimp [μ]; infer_instance
  exact XuGap.ActualSU2HaarU01.haar_unique μ

theorem originalNativeIdentityDensityInv944 (y:ℝ) (u:SU2):
    originalNativeBondDensity944 y 1 u⁻¹=originalNativeBondDensity944 y 1 u:=by
  simpa using originalNativeBondReverse944 y 1 u

theorem originalNativeIdentityDensityContinuous944 (y:ℝ):
    Continuous (originalNativeBondDensity944 y 1):=by
  unfold originalNativeBondDensity944
  exact ((originalNativeBondRawContinuous944 y).comp (continuous_id.mul continuous_const)).div_const _

theorem originalNativeCosContinuous944:Continuous originalNativeCos944:=by
  unfold originalNativeCos944 traceReal fundamental XuGap.ActualSU2HaarU01.mat
  fun_prop

theorem originalNativeOddTiltSym944 (y t:ℝ) (g:SU2→ℝ)
    (hodd:∀ u,g u⁻¹= -g u):
    (∫ u:SU2,Real.exp (t*g u)*originalNativeBondDensity944 y 1 u ∂gaugeHaar)=
      ∫ u:SU2,Real.exp (-t*g u)*originalNativeBondDensity944 y 1 u ∂gaugeHaar:=by
  letI:=originalNativeHaarInv944
  have h:=integral_inv_eq_self (fun u:SU2=>Real.exp (t*g u)*originalNativeBondDensity944 y 1 u) gaugeHaar
  change (∫ u:SU2,Real.exp (t*g u⁻¹)*originalNativeBondDensity944 y 1 u⁻¹ ∂gaugeHaar)=_ at h
  simp_rw [hodd,originalNativeIdentityDensityInv944,mul_neg,←neg_mul] at h
  exact h.symm

theorem originalNativeCoshRead944 (y t:ℝ) (g:SU2→ℝ) (hg:Continuous g):
    (∫ u:SU2,Real.cosh (t*g u)*originalNativeBondDensity944 y 1 u ∂gaugeHaar)=
      ((∫ u:SU2,Real.exp (t*g u)*originalNativeBondDensity944 y 1 u ∂gaugeHaar)+
      (∫ u:SU2,Real.exp (-t*g u)*originalNativeBondDensity944 y 1 u ∂gaugeHaar))/2:=by
  have hi (s:ℝ):Integrable (fun u:SU2=>Real.exp (s*g u)*originalNativeBondDensity944 y 1 u) gaugeHaar:=
    ((Real.continuous_exp.comp (continuous_const.mul hg)).mul (originalNativeIdentityDensityContinuous944 y)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he(u:SU2):Real.cosh (t*g u)*originalNativeBondDensity944 y 1 u=
      (Real.exp (t*g u)*originalNativeBondDensity944 y 1 u+
        Real.exp (-t*g u)*originalNativeBondDensity944 y 1 u)/2:=by
    rw [Real.cosh_eq,neg_mul];ring
  simp_rw [he]
  rw [integral_div,integral_add (hi t) (hi (-t))]

/-- Actual odd compact logarithm cutoff may replace its sine
coordinate on the admitted chart. C bounds the radial ln/sin ratio. -/
theorem originalNativeOddCutMgf944 (y t C:ℝ) (hy:0<y) (hC:0≤C)
    (g:SU2→ℝ) (hg:Continuous g) (hodd:∀ u,g u⁻¹= -g u)
    (hbound:∀ u,|g u|≤C*|originalNativeCos944 (originalNativeDirection944*u)|):
    (∫ u:SU2,Real.exp (t*g u)*originalNativeBondDensity944 y 1 u ∂gaugeHaar)≤
      Real.exp ((C*t)^2/(2*y)):=by
  let a:=fun u:SU2=>originalNativeCos944 (originalNativeDirection944*u)
  have ha:Continuous a:=originalNativeCosContinuous944.comp (continuous_const.mul continuous_id)
  have hG (b:SU2→ℝ) (hb:Continuous b) (s:ℝ):Integrable
      (fun u:SU2=>Real.cosh (s*b u)*originalNativeBondDensity944 y 1 u) gaugeHaar:=
    ((Real.continuous_cosh.comp (continuous_const.mul hb)).mul (originalNativeIdentityDensityContinuous944 y)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have e:=originalNativeCoshRead944 y t g hg
  rw [←originalNativeOddTiltSym944 y t g hodd] at e
  have e' : (∫ u:SU2,Real.cosh (t*g u)*originalNativeBondDensity944 y 1 u ∂gaugeHaar)=
    ∫ u:SU2,Real.exp (t*g u)*originalNativeBondDensity944 y 1 u ∂gaugeHaar:=e.trans (by ring)
  rw [←e']
  have hmono(u:SU2):Real.cosh (t*g u)*originalNativeBondDensity944 y 1 u≤
      Real.cosh ((C*t)*a u)*originalNativeBondDensity944 y 1 u:=by
    apply mul_le_mul_of_nonneg_right _ (originalNativeBondDensityPositive944 y hy.le 1 u).le
    apply Real.cosh_le_cosh.mpr
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hC]
    exact (mul_le_mul_of_nonneg_left (hbound u) (abs_nonneg t)).trans_eq (by ring)
  refine (integral_mono (hG g hg t) (hG a ha (C*t)) hmono).trans ?_
  rw [originalNativeCoshRead944 y (C*t) a ha]
  have hp:=originalNativeDirectionMgf944 y (C*t) hy
  have hm:=originalNativeDirectionMgf944 y (-(C*t)) hy
  rw [neg_sq] at hm
  apply (div_le_iff₀ (by norm_num:(0:ℝ)<2)).mpr
  linarith

#print axioms originalNativeHaarInv944
#print axioms originalNativeOddTiltSym944
#print axioms originalNativeCoshRead944
#print axioms originalNativeOddCutMgf944
end
end XuGap
