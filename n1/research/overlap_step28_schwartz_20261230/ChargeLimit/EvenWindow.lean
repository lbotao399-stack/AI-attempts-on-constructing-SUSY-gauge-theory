import ChargeLimit.CurrentWindow
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Even normalized smooth windows have a global quadratic
bound by the Lipschitz constant of the derivative. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}
variable {N : ℕ} {R B C D J : ℝ}
variable {χ ζ : Profile} {j : Current} {H : ℝ → ℝ}
variable {a b c e Φ : ℝ} {P : ℝ → ℝ}
variable {φ ψ : Profile} {g₄ : Current}

lemma even_zero (hd : DifferentiableAt ℝ χ 0) (he : ∀ z, χ (-z) = χ z) :
    fderiv ℝ χ 0 = 0 := by
  have h₁ : HasFDerivAt χ (fderiv ℝ χ 0) ((-id : Space → Space) 0) := by
    simpa using hd.hasFDerivAt
  have h₂ := h₁.comp (0:Space) (hasFDerivAt_id (𝕜:=ℝ) (0:Space)).neg
  rw [show χ ∘ (-id) = χ from funext he] at h₂
  have hu := h₂.unique hd.hasFDerivAt
  ext z
  have hz := DFunLike.congr_fun hu z
  simp only [ContinuousLinearMap.comp_apply,neg_apply,
    ContinuousLinearMap.id_apply,map_neg] at hz
  rw [zero_apply]
  linarith

theorem quadratic (hd : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (he : ∀ z, χ (-z) = χ z) (hn : χ 0 = 1) : ∃ B, Window χ B := by
  have hf := hd.differentiable (by simp)
  have hj := hd.fderiv_right (m:=∞) (by simp)
  obtain ⟨K,hK⟩ := hj.lipschitzWith_of_hasCompactSupport (hc.fderiv ℝ) (by simp)
  refine ⟨K,hd.continuous,hc,K.coe_nonneg,fun z => ?_⟩
  have hb (y : Space) (hy : y ∈ Metric.closedBall 0 ‖z‖) :
      ‖fderiv ℝ χ y‖ ≤ K * ‖z‖ := by
    have hu := hK.norm_sub_le y 0
    rw [even_zero (hf 0) he,sub_zero,sub_zero] at hu
    rw [Metric.mem_closedBall,dist_zero_right] at hy
    exact hu.trans (mul_le_mul_of_nonneg_left hy K.coe_nonneg)
  have hu := (convex_closedBall (0:Space) ‖z‖).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hf y) hb (Metric.mem_closedBall_self (norm_nonneg z))
    (show z ∈ Metric.closedBall 0 ‖z‖ by simp [Metric.mem_closedBall])
  rwa [Real.norm_eq_abs,hn,sub_zero,mul_assoc,← sq] at hu

end ChargeLimit.VacuumSign
