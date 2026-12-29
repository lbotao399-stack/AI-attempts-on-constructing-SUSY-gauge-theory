import LocalBounds.Continuum

/-!
# The full Hilbert adjoint from reducing finite-energy projections
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400
open Continuum (Sector Motion Generators Charges Grading Ops)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {e : Grading s} {q : Charges g e}

def reducesEnergy (s : Sector D) (A : Ops D) : Prop :=
  ∀ (r : ℝ) (h : 0 ≤ r) (v : D), s.P r (A.act v) = (A.act (s.cut.core h v) : H)

theorem reduce_of_preserves (A : Ops D)
    (a : ∀ (r : ℝ) (h : 0 ≤ r) (v : H),
      s.P r (A.act (s.cut.core h v)) = (A.act (s.cut.core h v) : H))
    (b : ∀ (r : ℝ) (h : 0 ≤ r) (v : H),
      s.P r (A.dagger.act (s.cut.core h v)) = (A.dagger.act (s.cut.core h v) : H)) :
    reducesEnergy s A := by
  intro r h v
  apply ext_inner_right ℂ
  intro u
  rw [s.cut.hermitian r h,← a r h v,s.cut.hermitian r h]
  change ⟪A.act v,s.cut.core h u⟫_ℂ = ⟪A.act (s.cut.core h v),s.cut.core h u⟫_ℂ
  rw [A.pair,A.pair]
  change _ = ⟪s.P r v,(A.dagger.act (s.cut.core h u) : H)⟫_ℂ
  rw [s.cut.hermitian r h,b]
  rfl

theorem adjoint_cut {A : Ops D} (a : reducesEnergy s A)
    (p : H × H) (hp : p ∈ A.unbounded.adjoint.graph) (r : ℝ) (h : 0 ≤ r) :
    (A.dagger.act (s.cut.core h p.1) : H) = s.P r p.2 := by
  obtain ⟨v,hv,hp'⟩ := A.unbounded.adjoint.mem_graph_iff.mp hp
  rw [← hv,← hp']
  apply s.dense.eq_of_inner_left
  intro u
  have d : Dense (A.unbounded.domain : Set H) := s.dense
  have t := LinearPMap.adjoint_isFormalAdjoint d v (s.cut.core h u)
  rw [s.cut.hermitian r h]
  change ⟪A.dagger.act (s.cut.core h v),u⟫_ℂ =
    ⟪A.unbounded.adjoint v,(s.cut.core h u : H)⟫_ℂ
  rw [A.dagger.pair,A.involution,t]
  change ⟪s.P r v,(A.act u : H)⟫_ℂ = _
  rw [s.cut.hermitian r h,a]
  rfl

theorem maximal_dagger {A : Ops D} (a : reducesEnergy s A) :
    A.unbounded.closure.adjoint = A.dagger.unbounded.closure := by
  rw [A.closure_adjoint s.dense]
  refine le_antisymm (LinearPMap.le_of_le_graph ?_) ?_
  · intro p hp
    have c := (A.dagger.closed s.dense).1
    refine c.mem_of_tendsto ((s.exhaust p.1).prodMk_nhds (s.exhaust p.2)) ?_
    filter_upwards with n
    rw [← adjoint_cut a p hp n (Nat.cast_nonneg n)]
    exact LinearPMap.le_graph_of_le A.dagger.unbounded.le_closure
      (A.dagger.unbounded.mem_graph (s.cut.core (Nat.cast_nonneg n) p.1))
  have k := (A.dagger.closed s.dense).2.2
  rwa [A.involution] at k

#print axioms XuGap.EnergyUnits.reduce_of_preserves
#print axioms XuGap.EnergyUnits.adjoint_cut
#print axioms XuGap.EnergyUnits.maximal_dagger

end EnergyUnits
end XuGap
