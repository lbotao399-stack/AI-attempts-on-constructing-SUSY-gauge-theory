import TargetUniformOrder.TestComplete
import TargetUniformOrder.Carrier

/-! Baire property for tests with prescribed closed support. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem baire {K : Set X} (hK : IsClosed K) : BaireSpace (testsOn K) := by
  letI : (𝓤 (TestSpace X)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  letI := test_complete X
  letI := (closed_tests hK).isComplete.completeSpace_coe
  infer_instance

end
end TargetReconstruction.UniformOrder
