import TargetUniformOrder.Table
import TargetUniformOrder.SuccessiveError

/-! On any compact support, the two countable tests are necessary and sufficient for the full uniform bound. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {K : Set X} {e : ℕ → TestSpace X} {A : ArrayForm X}

theorem bounds_iff [FiniteDimensional ℝ X] (hK : IsCompact K)
    (he : OnFamily K e) (hA : FiniteOrder A) :
    UniformBound A K ↔ ProbeBounds A e :=
  ⟨fun h => h.probes he,fun h => h.uniform hK he hA⟩

theorem lattice_bounds_iff {c : Paper.SU2 → ℝ} {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ} (Q : Atlas) {k : ℕ}
    (l : Fin k → Paper.Field) (r : ℕ) :
    UniformBound (latticeForm c N a β Z l) (Q.K k r) ↔
      ProbeBounds (latticeForm c N a β Z l) (Q.test k r) :=
  bounds_iff (Q.compact k r) (Q.family k r) sample_order

end
end TargetReconstruction.UniformOrder
