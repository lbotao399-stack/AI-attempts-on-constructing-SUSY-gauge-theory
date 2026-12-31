import TargetUniformOrder.Orders

/-! Recover a seminorm estimate by complex homogeneity, including the zero-gauge case. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem rescale {K : Set X} (hK : IsClosed K) {t : Orders} (ht : (0,0) ∈ t)
    {D r : ℝ} (hr : 0 < r) (A : TestSpace X →ₗ[ℂ] ℂ)
    (h : ∀ f ∈ testsOn K, gauge t f ≤ r → ‖A f‖ ≤ D) :
    ∀ f ∈ testsOn K, ‖A f‖ ≤ D / r * gauge t f := by
  intro f hf
  rcases (apply_nonneg (gauge t) f).eq_or_lt with he|hp
  · rw [zero_of_gauge ht f he.symm,map_zero,map_zero,norm_zero,mul_zero]
  let c : ℂ := ↑(r / gauge t f)
  have hc : ‖c‖ = r / gauge t f := Complex.norm_of_nonneg (by positivity)
  have h' := h (c • f) (supported_scale hK hf c) (by
    rw [map_smul_eq_mul,hc,div_mul_cancel₀ _ hp.ne'])
  rw [map_smul,norm_smul,hc] at h'
  field_simp at h' ⊢
  nlinarith

end
end TargetReconstruction.UniformOrder
