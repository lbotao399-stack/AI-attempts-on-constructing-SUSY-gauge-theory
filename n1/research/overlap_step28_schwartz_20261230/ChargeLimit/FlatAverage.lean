import ChargeLimit.FlatGradient

/-! A normalized average of translates of one word. The support
condition leaves space between the translated insertions and the
side of the cutoff. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.Flat
open VacuumSign
variable {K n m p : ℕ} {s t h R J C D L M ρ : ℝ}
variable {A B U : ℝ → ℝ → ℝ} {f g P : ℝ → ℝ}
variable {φ ψ χ ζ : Profile} {j g₄ G : Current}

structure Average (ψ : Profile) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ
  unit : (∫ y, ψ y) = 1
  small : ∀ y, 1/8 ≤ ‖y‖ → ψ y = 0

def localizer : ContDiffBump (0:Space) where
  rIn := 1/16
  rOut := 1/8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def probe := localizer.normed volume

theorem probe_average : Average probe where
  smooth := localizer.contDiff_normed
  compact := localizer.hasCompactSupport_normed
  unit := localizer.integral_normed
  small y hy := by
    by_contra he
    have hz : y ∈ Function.support (localizer.normed volume) := he
    rw [ContDiffBump.support_normed_eq,Metric.mem_ball,dist_zero_right] at hz
    exact hy.not_gt hz

def spread (ψ : Profile) (R : ℝ) (y : Space) := (R^3)⁻¹ * scale ψ R y

namespace Average
variable (b : Average ψ)
include b

lemma spread_unit (hR : 0 < R) : (∫ y, spread ψ R y) = 1 := by
  rw [volume_scale _ hR]
  simp only [spread,scale,inv_smul_smul₀ hR.ne',integral_const_mul,b.unit,mul_one,
    mul_inv_cancel₀ (pow_ne_zero 3 hR.ne')]

lemma spread_small (hR : 0 < R) {y : Space} (hy : spread ψ R y ≠ 0) : ‖y‖ ≤ R/8 := by
  by_contra! h
  have hm : 1/8 ≤ ‖R⁻¹ • y‖ := by
    rw [scale_norm hR,le_div_iff₀ hR]
    linarith
  exact hy (by rw [spread,scale,b.small _ hm,mul_zero])

lemma inside (hR : 0 < R) {y z : Space} (hy : spread ψ R y ≠ 0) (hz : ‖z‖ ≤ R/4) :
    scale fixed R (y+z) = 1 := plateau hR (b.spread_small hR hy) hz

end Average

def blend (χ ψ : Profile) (z : Space) := ∫ y, χ (z+y) * ψ y

lemma blend_eq (χ ψ : Profile) :
    blend χ ψ = convolution χ (fun x => ψ (-x)) (ContinuousLinearMap.mul ℝ ℝ) volume := by
  funext z
  rw [convolution_mul_swap,
    ← integral_neg_eq_self (fun x => χ (z-x) * ψ (-x)) volume]
  simp only [sub_neg_eq_add,neg_neg,blend]

lemma blend_test (hc : Continuous χ) (hk : HasCompactSupport χ) (b : Average ψ) :
    Continuous (blend χ ψ) ∧ HasCompactSupport (blend χ ψ) := by
  have he : HasCompactSupport (fun x => ψ (-x)) :=
    b.compact.comp_homeomorph (Homeomorph.neg Space)
  rw [blend_eq]
  exact ⟨he.continuous_convolution_right _ hc.locallyIntegrable
    (b.smooth.continuous.comp continuous_neg),hk.convolution _ he⟩

lemma Average.corr (b : Average ψ) : Continuous (corr ψ) ∧ HasCompactSupport (corr ψ) := by
  have he : VacuumSign.corr ψ = blend ψ ψ := by
    funext z
    rw [← corr_even ψ z]
    simp only [VacuumSign.corr,blend,sub_neg_eq_add,mul_comm,add_comm]
  rw [he]
  exact blend_test b.smooth.continuous b.compact b

end ChargeLimit.Flat
