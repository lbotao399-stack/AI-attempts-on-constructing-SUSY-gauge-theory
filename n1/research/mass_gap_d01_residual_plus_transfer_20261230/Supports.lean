import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! One spatial margin for a finite family of disjoint supports. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {E : Type*} [NormedAddCommGroup E]
/-- The supports may be empty. There is no separation condition on the time coordinates. -/
theorem reserves {k : ℕ} (S : Fin k → Set E) (hc : ∀ i, IsCompact (S i))
    (hd : ∀ i j, i < j → Disjoint (S i) (S j)) :
    ∃ ρ ε : ℝ, 0 < ε ∧ (∀ i, S i ⊆ Metric.closedBall 0 ρ) ∧
      ∀ i j, i < j → ∀ x ∈ S i, ∀ y ∈ S j, ε ≤ ‖x - y‖ := by
  obtain ⟨ρ, hρ⟩ := (isCompact_iUnion hc).isBounded.subset_closedBall 0
  let A := {p : Fin k × Fin k // p.1 < p.2}
  let C (p : A) := S p.val.1 ×ˢ S p.val.2
  have hC : IsCompact (⋃ p : A, C p) :=
    isCompact_iUnion fun p => (hc _).prod (hc _)
  have pos : ∀ z ∈ ⋃ p : A, C p, 0 < dist z.1 z.2 := by
    intro z hz
    obtain ⟨p, hp⟩ := Set.mem_iUnion.1 hz
    rw [dist_pos]
    exact fun e => Set.disjoint_left.1 (hd _ _ p.property) hp.1 (e.symm ▸ hp.2)
  obtain ⟨ε, he, hb⟩ := hC.exists_forall_le'
    (continuous_fst.dist continuous_snd).continuousOn pos
  refine ⟨ρ, ε, he, fun i => (Set.subset_iUnion _ i).trans hρ, ?_⟩
  intro i j hij x hx y hy
  rw [← dist_eq_norm]
  exact hb (x, y) (Set.mem_iUnion.2 ⟨⟨(i,j), hij⟩, hx, hy⟩)

#print axioms MassLift.reserves

end MassLift
end
