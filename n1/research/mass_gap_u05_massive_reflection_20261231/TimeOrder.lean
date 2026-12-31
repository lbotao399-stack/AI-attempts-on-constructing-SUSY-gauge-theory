import MassBridge.PositiveLimit

/-! Time-positive words in the lattice graph are upper words. A reversed reflected word followed by another positive word is time ordered. -/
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
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label} {A : Fin k → Fin k → ℂ}

theorem as_time (a : FieldNodes.Ordered w) : TimeOrdered (fun j => (w.get j).2) :=
  ⟨fun j => a.1 _ (List.get_mem w j),List.pairwise_iff_get.mp a.2⟩

theorem time_separated (a : FieldNodes.Ordered w) : Xi.SepA (Xi.tests w) := by
  have u := apart_iff.mp (time_apart (as_time a))
  have e := (Xi.sepA_tests w.get).mpr u
  rwa [List.ofFn_get] at e

theorem time_upper (a : FieldNodes.Positive w) : Upper 0 w := ⟨time_separated a.1,a.2⟩

theorem time_doubled (D : Notes tr) (a : FieldNodes.Positive u) (b : FieldNodes.Positive v) :
    FieldNodes.Ordered (doubled D 0 u v) := by
  have s := upper_doubled D (time_upper a) (time_upper b)
  refine ⟨fun p hp => s.1 _ (List.mem_map_of_mem hp),List.pairwise_append.mpr ⟨?_,b.1.2,?_⟩⟩
  · rw [reflW,List.pairwise_reverse,List.pairwise_map]
    refine a.1.2.imp fun {p q} h x hx y hy => ?_
    have e := h _ (reflT_supp hy) _ (reflT_supp hx)
    simp only [flip_apply,if_true,neg_lt_neg_iff] at e
    exact e
  · intro p hp q hq x hx y hy
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp)
    have e := a.2 _ hr _ (reflT_supp hx)
    have g := b.2 _ hq y hy
    simp only [flip_apply,if_true] at e
    linarith

#print axioms MassBridge.as_time
#print axioms MassBridge.time_separated
#print axioms MassBridge.time_upper
#print axioms MassBridge.time_doubled

end MassBridge
end
