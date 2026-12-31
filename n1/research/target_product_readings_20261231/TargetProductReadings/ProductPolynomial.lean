import TargetProductReadings.TensorBound
import TargetProductReadings.LatticeContinuous
import TargetProductReadings.ProductMode

/-! The localized polynomial estimate in the unmodified target normalization. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {R : ℕ → Regulator} {k : ℕ} {l : Fin k → Paper.Field}

theorem ProductTests.polynomial (p : ProductTests G j c R) (l : Fin k → Paper.Field)
    {b : Factors k} (hb : Cuts b) :
    ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ n ξ, ‖observed R c l (Boundary.tensor b) n ξ‖ ≤
      C * weight q ξ := by
  obtain ⟨D,h,hu⟩ := hb
  let A (n : ℕ) := (R n).form c l
  have hc (n : ℕ) : Continuous (fun u : Inputs D => A n (Boundary.tensor (vals u))) :=
    (R n).tensor_continuous c l
  have h0 (v : Factors k) (hv : InBox v D) : ∃ B : ℝ, ∀ n, ‖A n (Boundary.tensor v)‖ ≤ B := by
    obtain ⟨B,hB⟩ := (Metric.isBounded_range_of_tendsto _ (p k l v ⟨D,h,hv⟩)).exists_norm_le
    exact ⟨B,fun n => hB _ ⟨n,rfl⟩⟩
  simp only [observed_tensor h hu]
  exact tensor_bound h hc h0 _ (modulated_box h hu) (modulated_growth h hu)

theorem ProductTests.controlled (p : ProductTests G j c R) (l : Fin k → Paper.Field)
    {b : Factors k} (hb : Cuts b) : Controlled G j c R l (Boundary.tensor b) := by
  refine ⟨hb.time,?_,p.polynomial l hb⟩
  obtain ⟨D,h,hu⟩ := hb
  exact p.frequency l h hu

end
end TargetReconstruction.UniformOrder
