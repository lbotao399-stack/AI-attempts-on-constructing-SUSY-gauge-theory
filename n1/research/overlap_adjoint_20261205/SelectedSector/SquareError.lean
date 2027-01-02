import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Almost everywhere convergence from a summable list of mean
squares. The integrals concern ordinary scalar functions, even when
the vectors in the source depend on the point. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ}

theorem square_errors {f : ℕ → Λ → ℂ} (hi : ∀ n, Integrable (fun l => ‖f n l‖^2) μ)
    (hs : Summable fun n => ∫ l, ‖f n l‖^2 ∂μ) :
    ∀ᵐ l ∂μ, Tendsto (fun n => f n l) atTop (𝓝 0) := by
  let z : ℕ → Λ → ℝ := fun n l => ‖f n l‖^2
  have ha (n : ℕ) : AEMeasurable (fun l => ‖z n l‖ₑ) μ := (hi n).1.enorm
  have hm : ∫⁻ l, ∑' n, ‖z n l‖ₑ ∂μ ≠ ⊤ := by
    rw [lintegral_tsum ha]
    have he (n : ℕ) : ∫⁻ l, ‖z n l‖ₑ ∂μ = ‖∫ l, z n l ∂μ‖ₑ := by
      have hz (l : Λ) : 0 ≤ z n l := sq_nonneg _
      dsimp [enorm]
      rw [lintegral_coe_eq_integral _ (hi n).norm,ENNReal.coe_nnreal_eq,coe_nnnorm,
        Real.norm_of_nonneg (integral_nonneg hz)]
      simp only [coe_nnnorm,Real.norm_of_nonneg (hz _)]
    rw [funext he]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hs.abs)
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum ha) hm] with l hl
  have h : Summable fun n => ‖z n l‖ := by
    exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hl.ne
  have he := h.of_norm.tendsto_atTop_zero
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [z,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using he.sqrt

#print axioms XuGap.SelectedSector.square_errors
end XuGap.SelectedSector
