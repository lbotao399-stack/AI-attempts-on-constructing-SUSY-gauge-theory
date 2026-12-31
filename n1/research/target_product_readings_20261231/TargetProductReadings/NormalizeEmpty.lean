import TargetProductReadings.FieldMoves
import TargetProductReadings.SimpleData

/-! The vacuum word has unit normalization at every finite regulator and in the proposed integral. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {R : ℕ → Regulator} {k : ℕ} {l : Fin k → Paper.Field}

theorem empty_word (r : Regulator) (hc : IsCutoff c) (l : Fin 0 → Paper.Field)
    (f : Fin 0 → Space → ℂ) : physicalWord r c l f = 1 := by
  exact expectation_one r.size r.beta hc

theorem empty_target {o : Ops V} (E : Euclidean o G)
    (l : Fin 0 → Paper.Field) (f : Factors 0) :
    target G j l (Boundary.tensor f) = 1 := by
  have h : (volume : Measure (Fin 0 → Space)) = Measure.dirac 0 := Measure.volume_pi_eq_dirac _
  unfold target
  rw [h]
  simp [Boundary.tensor_apply,E.empty]

end
end TargetReconstruction.UniformOrder
