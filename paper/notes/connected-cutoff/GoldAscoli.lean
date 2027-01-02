import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-! # Compactness of a common uniform and Lipschitz bound -/
namespace Paper.Occupied
open Filter Topology
noncomputable section
variable {X : Type} [MetricSpace X]

theorem continuous_map_compact {C L : ℝ} (F : Set C(X,ℂ))
    (h : ∀ f ∈ F, (∀ u, ‖f u‖ ≤ C) ∧
      (∀ u v, ‖f u - f v‖ ≤ L * dist u v)) :
    UniformEquicontinuous ((↑) : F → X → ℂ) ∧ IsCompact (closure F) := by
  have he : UniformEquicontinuous ((↑) : F → X → ℂ) := by
    refine Metric.uniformEquicontinuous_of_continuity_modulus (fun t => L*t)
      (by simpa using! (continuous_const.mul continuous_id : Continuous fun t : ℝ => L*t).tendsto 0)
      _ fun u v f => ?_
    rw [dist_eq_norm]
    exact (h f.val f.property).2 u v
  refine ⟨he,?_⟩
  letI : T2Space (UniformOnFun X ℂ {K : Set X | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (Set.eq_univ_iff_forall.mpr fun x =>
      Set.mem_sUnion_of_mem (Set.mem_singleton x) (show IsCompact ({x} : Set X) from isCompact_singleton))
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (𝔖:={K : Set X | IsCompact K}) (F:=((↑) : C(X,ℂ) → X → ℂ))
    (fun _ hK => hK) ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    (fun K _ => he.equicontinuous.equicontinuousOn K) ?_
  intro _ _ u _
  refine ⟨Metric.closedBall (0:ℂ) C,isCompact_closedBall _ _,?_⟩
  intro f hf
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (h f hf).1 u

end
end Paper.Occupied
