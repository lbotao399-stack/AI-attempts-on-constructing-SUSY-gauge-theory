import SparseRunning.Probe

/-! Push an inhomogeneous radial equation through a fixed linear map. The sample values stay the same and the error constant scales by its norm. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow

namespace SparseRunning

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

theorem factor (M : V →L[ℂ] V) (ℓ : V →L[ℂ] ℂ)
    (N : W →L[ℂ] W) (μ : W →L[ℂ] ℂ) (J : V →L[ℂ] W)
    (act : ∀ x, J (M x) = N (J x)) (same : ∀ x, ℓ x = μ (J x))
    {F E : ℝ → V} {h γ C : ℝ} (p : 0 < h) (g : 0 < γ)
    (hE : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖E r‖ ≤ C * r ^ γ)
    (hF : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasDerivAt F ((r⁻¹ : ℝ) • (M (F r) + E r)) r)
    {d : ℕ} (hd : Module.finrank ℂ W ≤ d)
    (test : TraceTest d (fun m => ℓ (F (radius h m)))) : False := by
  apply excludes N μ (F := J ∘ F) (E := J ∘ E) (C := ‖J‖ * C) p g _ _ hd
  · simpa only [same, Function.comp_apply] using test
  · filter_upwards [hE] with r er
    exact (J.le_opNorm _).trans ((mul_le_mul_of_nonneg_left er (norm_nonneg J)).trans
      (le_of_eq (mul_assoc _ _ _).symm))
  · filter_upwards [hF] with r dr
    have z := (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r dr
    rw [map_smul, map_add] at z
    change HasDerivAt (J ∘ F) ((r⁻¹ : ℝ) • (J (M (F r)) + J (E r))) r at z
    rw [act] at z
    exact z

end SparseRunning

#print axioms SparseRunning.factor
