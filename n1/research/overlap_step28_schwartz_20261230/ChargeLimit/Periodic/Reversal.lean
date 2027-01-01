import ChargeLimit.Periodic.Regular

/-! Stability under the reflected complex adjoint, with no change in the bound. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq L] {n K M R : ℝ} {t : ℂ}
  {A B : ℂ → Mat I J} {C : ℂ → Mat J L} {D : ℂ → Mat I I}
open scoped ComplexConjugate

lemma Bound.reverse (ha : Bound n K A) : Bound n K (fun t => (A (conj t))ᴴ) := by
  refine ⟨ha.one,fun t ht => ?_⟩
  have hh := ha.estimate (conj t) (by simpa using ht)
  rw [map_zero,← conjTranspose_sub,l2_opNorm_conjTranspose,l2_opNorm_conjTranspose]
  simpa using hh

end ChargeLimit.VectorLoop.WindowBound
