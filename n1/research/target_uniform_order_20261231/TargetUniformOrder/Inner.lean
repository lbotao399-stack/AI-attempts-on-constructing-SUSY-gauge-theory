import TargetUniformOrder.Data
import TargetUniformOrder.Dominated

/-! Cutoff convergence for every supported test and measurability of the limiting responses. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper
variable {c : SU2 → ℝ} {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ}
  {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {k : ℕ} {l : Fin k → Paper.Field} {K : Set (Fin k → Space)}

theorem inner_read (m : ℕ) (b : ℕ → Sites k → ℂ) {T : Frequency k → ℂ}
    (he : ∀ᵐ ξ, Tendsto (fun n => response c N a β Z l m n (b n) ξ) atTop (𝓝 (T ξ)))
    {B : ℝ} {p : ℕ}
    (hu : ∀ᶠ n in atTop, (∀ y ∈ K, b n y = 1) ∧
      ∀ ξ, ‖response c N a β Z l m n (b n) ξ‖ ≤ B * weight p ξ)
    (f : TestSpace (Sites k)) (hf : f ∈ testsOn K) :
    AEStronglyMeasurable T ∧ Tendsto (fun n => latticeForm c N a β Z l m n f)
      atTop (𝓝 (∫ ξ, T ξ * transformed (chart (Sites k)) f ξ)) := by
  have hc (n : ℕ) : AEStronglyMeasurable (response c N a β Z l m n (b n)) :=
    (response_continuous m n (b n)).aestronglyMeasurable
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop hc he,?_⟩
  apply Tendsto.congr' _ (response_limit he (Eventually.of_forall hc)
    (hu.mono (fun n hn => Eventually.of_forall hn.2)) (transformed (chart (Sites k)) f))
  filter_upwards [hu] with n hn
  exact (lattice_read m n hn.1 f hf).symm

end
end TargetReconstruction.UniformOrder
