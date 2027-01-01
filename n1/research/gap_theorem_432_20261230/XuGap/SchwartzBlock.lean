import Mathlib
import MassGapBootstrap

/-!
# Transfer on Schwartz tests, Xu C.1

The same argument works on the time axis and on spacetime. Integrate
by parts on the test after restricting both sides to bounded intervals.
-/

noncomputable section

open MeasureTheory Measure

open scoped SchwartzMap

namespace XuGap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    (ν : Measure X) [IsAddHaarMeasure ν]

def weightIntegral : ℝ :=
  2 ^ ν.integrablePower * ∫ x : X, (1 + ‖x‖) ^ (-(ν.integrablePower : ℝ)) ∂ν

def smearTest : Seminorm ℂ 𝓢(X, ℂ) :=
  SchwartzMap.seminorm ℂ 0 0 + SchwartzMap.seminorm ℂ ν.integrablePower 0

def blockTest (v : X) (N : ℕ) : Seminorm ℂ 𝓢(X, ℂ) :=
  smearTest ν + (smearTest ν).comp ((LineDeriv.lineDerivOpCLM ℂ 𝓢(X, ℂ) v)^N).toLinearMap

omit [IsAddHaarMeasure ν] [BorelSpace X] [FiniteDimensional ℝ X] [NormedSpace ℝ X] in
theorem weightIntegral_nonneg : 0 ≤ weightIntegral ν := by
  unfold weightIntegral
  exact mul_nonneg (by positivity) (integral_nonneg (fun _ => by positivity))

theorem schwartz_L1 (f : 𝓢(X, ℂ)) : (∫ x, ‖f x‖ ∂ν) ≤ weightIntegral ν * smearTest ν f := by
  simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, zero_add, weightIntegral, smearTest,
    _root_.add_apply] using f.integral_pow_mul_iteratedFDeriv_le ℂ ν 0 0

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem smear_integrable (f : 𝓢(X, ℂ)) {U : X → Y} {M : ℝ}
    (hu : Continuous U) (hm : ∀ x, ‖U x‖ ≤ M) :
    Integrable (fun x => f x • U x) ν := by
  refine (f.integrable.norm.mul_const M).mono'
    (f.continuous.smul hu).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hm x) (norm_nonneg _)

omit [IsAddHaarMeasure ν] [BorelSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup X] [NormedSpace ℝ X] in

theorem convolution_L1 (f : X → ℂ) (hf : Integrable f ν) {U : X → Y}
    {M : ℝ} (hm : ∀ x, ‖U x‖ ≤ M) :
    ‖∫ x, f x • U x ∂ν‖ ≤ (∫ x, ‖f x‖ ∂ν) * M := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hf.norm.mul_const M) (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hm x) (norm_nonneg _)

variable [CompleteSpace Y] {v : X} {U : X → Y} {M : ℝ}

theorem schwartz_ibp (f : 𝓢(X, ℂ)) (D : Y →L[ℂ] Y)
    (hu : Continuous U) (hm : ∀ x, ‖U x‖ ≤ M)
    (hd : ∀ x, HasLineDerivAt ℝ U (D (U x)) x v) :
    D (∫ x, f x • U x ∂ν) = -∫ x, (LineDeriv.lineDerivOpCLM ℂ 𝓢(X, ℂ) v f) x • U x ∂ν := by
  have hdU : ∀ x, ‖D (U x)‖ ≤ ‖D‖ * M := fun x =>
    (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hm x) (norm_nonneg _))
  have df (x : X) : HasLineDerivAt ℝ (⇑f) ((LineDeriv.lineDerivOpCLM ℂ 𝓢(X, ℂ) v f) x) x v := by
    rw [LineDeriv.lineDerivOpCLM_apply]
    exact f.differentiableAt.hasFDerivAt.hasLineDerivAt v
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.lsmul ℝ ℂ)
    (smear_integrable ν (LineDeriv.lineDerivOpCLM ℂ 𝓢(X, ℂ) v f) hu hm)
    (smear_integrable ν f (D.continuous.comp hu) hdU) (smear_integrable ν f hu hm)
    (fun x _ => df x) (fun x _ => hd x)
  rw [← D.integral_comp_comm (smear_integrable ν f hu hm)]
  simp_rw [map_smul]
  exact h

theorem schwartz_transfer (f : 𝓢(X, ℂ)) (D : Y →L[ℂ] Y) {h : ℝ}
    (hh : 0 ≤ h) (gap : ∀ u, h * ‖u‖ ≤ ‖D u‖)
    (hu : Continuous U) (hm : ∀ x, ‖U x‖ ≤ M)
    (hd : ∀ x, HasLineDerivAt ℝ U (D (U x)) x v) (N : ℕ) :
    h^N * ‖∫ x, f x • U x ∂ν‖ ≤
      (∫ x, ‖((LineDeriv.lineDerivOpCLM ℂ 𝓢(X, ℂ) v)^N) f x‖ ∂ν) * M := by
  induction N generalizing f with
  | zero =>
    rw [pow_zero, one_mul, pow_zero]
    exact convolution_L1 ν f f.integrable hm
  | succ N ih =>
    rw [pow_succ h, mul_assoc, pow_succ, mul_apply_eq_comp]
    refine le_trans (mul_le_mul_of_nonneg_left (gap _) (pow_nonneg hh N)) ?_
    rw [schwartz_ibp ν f D hu hm hd, norm_neg]
    exact ih _

end XuGap
