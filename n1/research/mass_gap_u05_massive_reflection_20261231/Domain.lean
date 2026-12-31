import MassBridge.NativeBounds

/-! The separated domain is the domain of Xi on all labels, and includes every time-ordered tuple. -/
noncomputable section
namespace MassBridge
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
open XuGap.CommonOS
variable {f g : Fin k → Test}
variable {ρ ε : ℝ} {X : ArrayOf Label} {G : Set Label} {p c : ℕ → ℕ}

theorem apart_of_word (V : Fin k → Label)
    (h : Xi.SepA (Xi.tests (BoundsSplit.word V f))) : OffDiagonal f := by
  obtain ⟨δ,hδ,a⟩ := sepA_sep _ h
  obtain ⟨ρ,b⟩ := sepA_ball _ h
  refine ⟨ρ,δ,hδ,fun j => b (V j,f j) ?_,?_⟩
  · exact List.mem_ofFn.mpr ⟨j,rfl⟩
  · unfold BoundsSplit.word at a
    rw [List.pairwise_ofFn] at a
    exact fun i j h => a h

theorem apart_iff : OffDiagonal f ↔ Xi.Sp f := by
  constructor
  · rintro ⟨ρ,ε,e,h⟩
    refine ⟨fun j => (isCompact_closedBall (0:E4) ρ).of_isClosed_subset isClosed_closure
      (h.1 j),?_⟩
    intro i j a
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne a with g|g
    · have t := h.2 i j g x hx x hy
      simp only [sub_self,norm_zero] at t
      exact not_le_of_gt e t
    · have t := h.2 j i g x hy x hx
      simp only [sub_self,norm_zero] at t
      exact not_le_of_gt e t
  · intro h
    exact apart_of_word (fun _ => 0) ((Xi.sepA_tests _).mpr h)

theorem time_apart (h : TimeOrdered f) : OffDiagonal f := by
  obtain ⟨b,hb⟩ := XuGap.CommonOS.covered h
  obtain ⟨ρ,ε,e,u⟩ := slab_implies b
  exact ⟨ρ,ε,e,apart_time (u f hb)⟩

#print axioms MassBridge.apart_of_word
#print axioms MassBridge.apart_iff
#print axioms MassBridge.time_apart

end MassBridge
end
