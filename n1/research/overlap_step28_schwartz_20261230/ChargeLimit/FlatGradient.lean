import ChargeLimit.FlatSides

/-! Coordinate derivatives of the actual fixed spatial cutoff.
The scale factor and the plateau at the current insertions
follow from differentiation and the support geometry. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.Flat
open VacuumSign
variable {K n m p : ℕ} {s t h R J C D L M ρ : ℝ}
variable {A B U : ℝ → ℝ → ℝ} {f g P : ℝ → ℝ}
variable {φ ψ χ ζ : Profile} {j g₄ G : Current}

def axis (i : Fin 3) := EuclideanSpace.single i (1:ℝ)

def gradient (φ : Profile) (i : Fin 3) (z : Space) := fderiv ℝ φ z (axis i)

lemma scaled_gradient (hφ : Differentiable ℝ φ) (R : ℝ) (i : Fin 3) :
    gradient (scale φ R) i = weight (gradient φ i) R := by
  funext z
  have hd : HasFDerivAt (scale φ R)
      ((fderiv ℝ φ (R⁻¹ • z)).comp (R⁻¹ • ContinuousLinearMap.id ℝ Space)) z :=
    (hφ _).hasFDerivAt.comp z ((hasFDerivAt_id (𝕜:=ℝ) z).const_smul R⁻¹)
  rw [gradient,hd.fderiv,ContinuousLinearMap.comp_apply,smul_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]
  rfl

lemma fixed_gradient (i : Fin 3) : Annular (gradient fixed i) (1/2) := by
  refine ⟨by norm_num,(fixed_smooth.continuous_fderiv (by simp)).clm_apply continuous_const,
    fixed_local.compact.fderiv_apply ℝ (axis i),fun z hz => ?_⟩
  have he : fixed =ᶠ[𝓝 z] (fun _ => 1) := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with u hu
    exact fixed_local.one u hu.le
  rw [gradient,he.fderiv_eq,fderiv_const_apply,zero_apply]

lemma scale_norm (hR : 0 < R) (z : Space) : ‖R⁻¹ • z‖ = ‖z‖ / R := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),div_eq_inv_mul]

lemma plateau (hR : 0 < R) {y z : Space} (hy : ‖y‖ ≤ R/8) (hz : ‖z‖ ≤ R/4) :
    scale fixed R (y+z) = 1 := by
  apply fixed_local.one
  rw [scale_norm hR,div_le_iff₀ hR]
  linarith [norm_add_le y z]

end ChargeLimit.Flat
