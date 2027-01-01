import ChargeLimit.PanelRows

/-! The uniform inverse estimate persists on a fixed row perturbation ball. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.TraceBound

open Matrix
variable {J : Type} [Fintype J] {A B C : Matrix J J ℝ} {M : ℝ}

variable [DecidableEq J] {δ : ℝ}

lemma stable (ha : A.det ≠ 0) (h : rows A⁻¹ M) (hm : 0 ≤ M)
    (hb : rows (B-A) δ) (hd : 0 ≤ δ) (hs : M * δ ≤ 1/2) :
    B.det ≠ 0 ∧ rows B⁻¹ (2 * M) := by
  have lower (v : J → ℝ) : ‖v‖ ≤ 2 * M * ‖B *ᵥ v‖ := by
    have hv := act h hm (A *ᵥ v)
    rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha),one_mulVec] at hv
    have he : A *ᵥ v = B *ᵥ v - (B-A) *ᵥ v := by rw [sub_mulVec,sub_sub_cancel]
    rw [he] at hv
    have hu := hv.trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add le_rfl (act hb hd v))) hm)
    linarith only [hu,mul_le_mul_of_nonneg_right hs (norm_nonneg v)]
  have hn : B.det ≠ 0 := by
    intro hz
    obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    have hl := lower v
    rw [he,norm_zero,mul_zero] at hl
    exact hv (norm_le_zero_iff.mp hl)
  refine ⟨hn,test (fun v => ?_) (by positivity)⟩
  have ht := lower (B⁻¹ *ᵥ v)
  rwa [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),one_mulVec] at ht

end ChargeLimit.TraceBound
