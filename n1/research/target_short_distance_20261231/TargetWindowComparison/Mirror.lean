import TargetShortDistance.Layout

/-! Measure-preserving time reflections, applied coordinate by coordinate. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

theorem flip_norm (x : Space) : ‖flip x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : i = 3
  · rw [e,reverse_time,norm_neg]
  simp [flip,e]

def reflectedIso : Space ≃ₗᵢ[ℝ] Space :=
  { mirror.toLinearEquiv with norm_map' := flip_norm }

theorem mirror_preserves : MeasurePreserving flip volume volume :=
  reflectedIso.measurePreserving

end
end TargetReconstruction.ShortTest
