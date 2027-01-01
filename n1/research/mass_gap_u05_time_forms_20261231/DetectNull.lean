import TimeForms.Detect

/-! A label annihilated in all ordered smearings lies in the full null space once the subspace respects parity. -/
noncomputable section
namespace TimeForms
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}
variable {σ : Trajectory} {T : Renormalization σ} {s t M : ℝ}
variable {K : Set ℝ} {f : Fin k → Test} {A : Fin k → Label} {d : Fin k → ℝ}
variable {x : Fin k → E4} {ε : ℝ}

theorem point_vanish (a : FieldNodes.PointClauses S P o) (h : chron x)
    (e : ∀ f, TimeOrdered f → S k A f = 0) : P k x A = 0 := by
  by_contra b
  obtain ⟨c,ε,hε,u⟩ := direction a h b
  obtain ⟨v,z⟩ := detect a h c hε u
  simp [e _ v] at z

theorem ordered_nullspace (a : FieldNodes.PointClauses S P o) (Z : Submodule ℂ Label)
    (p : ∀ V ∈ Z, o.par V ∈ Z)
    (e : ∀ (w : Word) (u : Mark), FieldNodes.Ordered w → u ∈ w → u.1 ∈ Z →
        FieldNodes.val S w = 0) :
    Z ≤ FieldNodes.null P := by
  refine FieldNodes.null_of_ordered a Z p ?_
  intro k i A x hi h
  refine point_vanish a h ?_
  intro f hf
  let m := fun j => (A j, f j)
  have b := e (List.ofFn m) (m i) ((ofFn_time m).mpr hf) (List.mem_ofFn.mpr ⟨i,rfl⟩) hi
  rw [ofFn_val] at b
  exact b

#print axioms TimeForms.point_vanish
#print axioms TimeForms.ordered_nullspace

end TimeForms
end
