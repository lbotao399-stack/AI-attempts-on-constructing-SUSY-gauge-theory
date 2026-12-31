import ChargeLimit.Autocorrelation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Explicit default tests. Both shapes have support in the unit
ball, and the local cutoff is flat on the half ball. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}
variable {N : ℕ} {R B C D J : ℝ}
variable {χ ζ : Profile} {j : Current} {H : ℝ → ℝ}
variable {a b c e Φ : ℝ} {P : ℝ → ℝ}
variable {φ ψ : Profile} {g₄ : Current}

def radial : ContDiffBump (0:Space) where
  rIn := 1/2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def fixed : Profile := radial

theorem fixed_smooth : ContDiff ℝ ∞ fixed := radial.contDiff

theorem fixed_even (z : Space) : fixed (-z) = fixed z := radial.neg z

theorem fixed_local : Local fixed where
  cont := fixed_smooth.continuous
  one z hz := radial.one_of_mem_closedBall
    (by simpa only [Metric.mem_closedBall,dist_zero_right,radial] using hz)
  zero z hz := radial.zero_of_le_dist (by simpa only [dist_zero_right,radial] using hz)
  range _ := ⟨radial.nonneg,radial.le_one⟩

lemma fixed_mass : 0 < ∫ z, fixed z ^ 2 := by
  have hi : HasCompactSupport (fun z => fixed z ^ 2) := by
    simp only [sq]
    exact fixed_local.compact.mul_right (f':=fixed)
  apply (fixed_local.cont.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x:=(0:Space)) hi (fun z => sq_nonneg _)
  simp [fixed_local.one 0 (by norm_num)]

def normalized (φ : Profile) (z : Space) := (Real.sqrt (∫ y, φ y ^ 2))⁻¹ * φ z

theorem normalized_shape (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hm : 0 < ∫ z, φ z ^ 2) : Shape (normalized φ) := by
  refine ⟨contDiff_const.mul hd,hc.mul_left (f:=fun _ => (Real.sqrt (∫ y, φ y ^ 2))⁻¹),?_⟩
  simp only [normalized,mul_pow,inv_pow,Real.sq_sqrt hm.le,integral_const_mul,
    inv_mul_cancel₀ hm.ne']

theorem fixed_shape : Shape (normalized fixed) :=
  normalized_shape fixed_smooth fixed_local.compact fixed_mass

end ChargeLimit.VacuumSign
