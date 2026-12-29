import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! Actual compact SU2 price s=1-cos θ and quadratic strip factor for
its extracted probability law. Original Components §2, November §7.1. -/
namespace XuGap
open MeasureTheory
noncomputable section

def originalCompactNoisePrice944 (x:ℝ):ℝ:=1-Real.cos x

theorem originalCompactNoiseChord944 (x:ℝ) (hx:0≤x) (hπ:x≤Real.pi):
    2/Real.pi^2*x^2 ≤ originalCompactNoisePrice944 x ∧
      originalCompactNoisePrice944 x ≤ x^2/2:=by
  have h₁:=Real.cos_le_one_sub_mul_cos_sq (show |x|≤Real.pi from by simpa [abs_of_nonneg hx] using hπ)
  have h₂:=Real.one_sub_sq_div_two_le_cos (x:=x)
  unfold originalCompactNoisePrice944
  constructor <;> linarith

theorem originalCompactNoiseHaarLower944 (x:ℝ) (hx:0≤x) (hπ:x≤Real.pi/2):
    (2/Real.pi*x)^2≤Real.sin x^2:=
  pow_le_pow_left₀ (by positivity) (Real.mul_le_sin hx hπ) 2

theorem originalCompactNoiseHaarUpper944 (x:ℝ):
    Real.sin x^2≤x^2:=Real.sin_sq_le_sq

def originalCompactNoisePhase944 {Ω:Type} (s:Ω→ℝ) (b:ℝ) (ω:Ω):ℂ:=
  Complex.exp (((b*s ω:ℝ):ℂ)*Complex.I)

theorem originalCompactNoisePhaseRe944 {Ω:Type} (s:Ω→ℝ) (b:ℝ) (ω:Ω):
    (originalCompactNoisePhase944 s b ω).re=Real.cos (b*s ω):=by
  unfold originalCompactNoisePhase944
  rw [Complex.exp_re]
  simp

theorem originalCompactNoiseReRatio944 {Ω:Type} [MeasurableSpace Ω]
    (μ:Measure Ω) [IsProbabilityMeasure μ] (s:Ω→ℝ) (b:ℝ)
    (hP:Integrable (originalCompactNoisePhase944 s b) μ)
    (hS:Integrable (fun ω=>s ω^2) μ):
    1-b^2/2*(∫ ω,s ω^2 ∂μ)≤(∫ ω, originalCompactNoisePhase944 s b ω ∂μ).re:=by
  change _ ≤ RCLike.re (∫ ω, originalCompactNoisePhase944 s b ω ∂μ)
  rw [←integral_re hP]
  have h₁:Integrable (fun _ :Ω=>(1:ℝ)) μ:=integrable_const _
  have h₂:Integrable (fun ω=>b^2/2*s ω^2) μ:=hS.const_mul _
  have hh:=integral_mono (h₁.sub h₂) hP.re (fun ω=> by
    change 1-b^2/2*s ω^2≤(originalCompactNoisePhase944 s b ω).re
    rw [originalCompactNoisePhaseRe944]
    convert Real.one_sub_sq_div_two_le_cos (x:=b*s ω) using 1;ring)
  simpa [integral_sub h₁ h₂,integral_const_mul] using hh

theorem originalCompactNoiseReciprocal944 (R:ℂ) (d:ℝ)
    (hd:0≤d) (hd':d≤1/2) (hR:1-d≤R.re):
    R≠0 ∧ ‖R‖⁻¹≤Real.exp (2*d):=by
  have hp:0<R.re:=by linarith
  have hz:0<1-d:=by linarith
  have hn:(1-d)≤‖R‖:=hR.trans (Complex.re_le_norm _)
  constructor
  · intro h
    simp [h] at hp
  · calc
      _≤(1-d)⁻¹:=inv_anti₀ hz hn
      _≤1+2*d:=by
        rw [←one_div]
        apply (div_le_iff₀ hz).mpr
        nlinarith [mul_nonneg hd (show 0≤1-2*d by linarith)]
      _≤_:=by simpa [add_comm] using Real.add_one_le_exp (2*d)

#print axioms originalCompactNoiseChord944
#print axioms originalCompactNoiseHaarLower944
#print axioms originalCompactNoiseHaarUpper944
#print axioms originalCompactNoisePhaseRe944
#print axioms originalCompactNoiseReRatio944
#print axioms originalCompactNoiseReciprocal944
end
end XuGap
