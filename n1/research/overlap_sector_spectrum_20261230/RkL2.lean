import RkVariance
import RkDiagonal

/-! All entries may be sampled on one strictly increasing sequence. -/
noncomputable section
open MeasureTheory Filter Topology
namespace SectorRank
variable {Ω J : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Countable J]

theorem common_moments {f : J → ℕ → Ω → ℂ} {z : J → ℂ}
    (h : ∀ i, Moments μ (f i) (z i)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun k => f i (σ k) ω) atTop (𝓝 (z i)) := by
  obtain ⟨σ,hs,hsq⟩ := common_errors (e := fun i q ω => ‖f i q ω - z i‖ ^ 2)
    (fun i q => square_integrable ((h i).1 q) ((h i).2.1 q))
    (fun _ _ _ => sq_nonneg _) (fun i => variance (h i))
  refine ⟨σ,hs,?_⟩
  filter_upwards [hsq] with ω lim
  intro i
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp (lim i))

#print axioms SectorRank.common_moments
end SectorRank
