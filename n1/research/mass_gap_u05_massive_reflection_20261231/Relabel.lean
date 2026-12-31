import MassBridge.ReflectionRow

/-! Changing labels leaves all three geometric restrictions in Strict unchanged. -/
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
variable {u v q : Word} {A : Set Label} {x y' : Label} {s : ℂ} {φ : Test}

theorem relabel (h : Strict tr i μ δ A u)
    (e : v.map Prod.snd = u.map Prod.snd) : Strict tr i μ δ Set.univ v := by
  have sub : ∀ p ∈ v, ∃ q ∈ u, q.2 = p.2 := by
    intro p hp
    rw [← List.mem_map (f := Prod.snd),← e]
    exact List.mem_map_of_mem hp
  refine ⟨fun _ _ => Set.mem_univ _,?_,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,t⟩ := sub p hp
    rw [← t]
    exact h.2.1 q hq
  · intro p hp
    obtain ⟨q,hq,t⟩ := sub p hp
    rw [← t]
    exact h.2.2.1 q hq
  · let S := fun f g : Test => ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, δ ≤ ‖x-y‖
    have s : (u.map Prod.snd).Pairwise S := List.pairwise_map.mpr h.2.2.2
    rw [← e] at s
    rw [List.pairwise_map] at s
    exact s

theorem slot_map (u v : Word) (x y : Label) (φ : Test) :
    (u ++ (x,φ) :: v).map Prod.snd = (u ++ (y,φ) :: v).map Prod.snd := by
  simp

#print axioms MassBridge.relabel
#print axioms MassBridge.slot_map

end MassBridge
end
