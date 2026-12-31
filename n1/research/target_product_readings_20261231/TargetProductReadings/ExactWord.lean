import TargetProductReadings.SumLaw
import TargetProductReadings.Expand
import TargetUniformOrder.Regulator

/-! The literal lattice correlation on a product is one normalized expectation of an ordered word. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {N : ℕ+} {c : SU2 → ℝ} {k : ℕ}

theorem same_expectation (a β : ℝ) (hc : IsCutoff c) (Z : Matrix Paper.Field Paper.Field ℂ)
    (l : Fin k → Paper.Field) (f : Fin k → Space → ℂ) :
    latticeCorrelation (N := N) a β c Z l (fun y => ∏ i, f i (y i)) =
      expectation (N := N) β c (insertions a Z l f) := by
  have he : (insertions (N := N) a Z l f) =
      (fun U => ∑ x : Fin k → Lattice N, markWeight a f x • rawWord Z l x U) :=
    funext (insertions_eq a Z l f)
  rw [he,weighted_expectation β hc (markWeight a f) (rawWord Z l) (tame_word Z l)]
  rfl

theorem tensor_expectation (r : Regulator) (hc : IsCutoff c)
    (l : Fin k → Paper.Field) (b : Factors k) :
    r.form c l (Boundary.tensor b) =
      expectation (N := r.size) r.beta c (insertions r.mesh r.Z l (fun i => b i)) :=
  same_expectation r.mesh r.beta hc r.Z l (fun i => b i)

end
end TargetReconstruction.UniformOrder
