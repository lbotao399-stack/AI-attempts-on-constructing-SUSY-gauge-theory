import ChargeLimit.Profiles
import ChargeLimit.Laplace
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! A single Schwartz multiplier with value one at zero and compact
negative inverse Fourier support. Frequencies use radians in Paper.Target
and cycles in Mathlib. -/
noncomputable section
open MeasureTheory Complex FourierTransform
open scoped SchwartzMap FourierTransform
namespace ChargeLimit.Spectrum

def bump : 𝓢(ℝ,ℂ) :=
  ((Physical.unitBump ℝ).hasCompactSupport_normed (μ:=volume) |>.comp_left
    (g:=Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ((Physical.unitBump ℝ).contDiff_normed (μ:=volume)))

@[simp] lemma bump_apply (x : ℝ) : bump x = ↑((Physical.unitBump ℝ).normed volume x) := rfl

lemma bump_vanish (x : ℝ) (hx : 2 ≤ x) : bump x = 0 := by
  rw [bump_apply,ofReal_eq_zero]
  by_contra he
  have h : x ∈ Function.support ((Physical.unitBump ℝ).normed volume) := he
  rw [ContDiffBump.support_normed_eq, Metric.mem_ball, dist_zero_right,Real.norm_eq_abs] at h
  exact (not_lt_of_ge (hx.trans (le_abs_self x))) h

def base : 𝓢(ℝ,ℂ) := bump.compSubConstCLM ℂ (-3)
def φ : 𝓢(ℝ,ℂ) := 𝓕 base

lemma base_vanish (x : ℝ) (hx : 0 ≤ x) : base x = 0 :=
  bump_vanish (x-(-3)) (by linarith)

lemma φ_zero : φ 0 = 1 := by
  change (𝓕 base : 𝓢(ℝ,ℂ)) 0 = _
  rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
  simp only [mul_zero,ofReal_zero,zero_mul,exp_zero,one_smul]
  change (∫ v : ℝ, bump (v - -3)) = _
  simp_rw [sub_neg_eq_add]
  rw [integral_add_right_eq_self]
  simp only [bump_apply,integral_complex_ofReal,ContDiffBump.integral_normed,ofReal_one]

theorem φ_orthogonal : orthogonal φ := by
  intro p hp
  let x := p/(2*Real.pi)
  have hz : 𝓕⁻ (φ : ℝ → ℂ) x = 0 := by
    rw [← SchwartzMap.fourierInv_coe,φ,fourierInv_fourier_eq]
    exact base_vanish x (by unfold x; positivity)
  rw [Real.fourierInv_eq'] at hz
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)) hz
  dsimp only
  rw [smul_eq_mul,mul_comm (φ t)]
  rw [show inner ℝ t x = x*t from rfl,show 2*Real.pi*(x*t) = p*t by
    unfold x; field_simp [Real.pi_ne_zero],ofReal_mul]
  ring_nf

end ChargeLimit.Spectrum
