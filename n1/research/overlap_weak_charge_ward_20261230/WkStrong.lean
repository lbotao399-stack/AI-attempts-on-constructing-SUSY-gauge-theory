import WkProduct

/-!
# Strong convergence on the local span is sufficient
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

theorem matrix_of_norm {X : ℕ → Module.End ℂ T.U.smooth}
    {Q : Module.End ℂ T.U.smooth}
    (a : ∀ v ∈ T.localVectors, Tendsto (fun n => ‖(X n v : T.H) - (Q v : T.H)‖)
      atTop (𝓝 0)) : MatrixLimit T X Q := by
  intro v hv w _
  have e : Tendsto (fun n => (X n v : T.H)) atTop (𝓝 (Q v : T.H)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact a v hv
  exact tendsto_const_nhds.inner e

#print axioms WeakWard.matrix_of_norm
end WeakWard
