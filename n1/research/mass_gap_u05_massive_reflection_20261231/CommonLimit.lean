import MassBridge.Joint

/-! Once the mass and ordered fields have been fixed, choose both sequences and the same joint limit before any ordinary contact representative. -/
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

def Joint.selection (h : AllApart X p c) (j : Joint R X p c) (hp : StrictMono p)
    (hc : StrictMono c) : LatticeGap.Selection R :=
  ⟨p,c,hp,hc,outer X p c,j.limit h hp hc⟩

theorem Native.common (h : Native D) :
    ∃ p c, StrictMono p ∧ StrictMono c ∧ AllApart (readings (restore D)) p c ∧
      ∀ R : Renormalization tr, Near tr (Xi.corrA R) (corrAO (restore D)) →
        Joint R (readings (restore D)) p c ∧
        ∃ s : LatticeGap.Selection R, s.p = p ∧ s.c = c ∧ s.S = outer (readings (restore D)) p c := by
  obtain ⟨p,c,hp,hc,b⟩ := h.converges
  refine ⟨p,c,hp,hc,b,fun R x => ?_⟩
  have j := b.joint hp hc x
  exact ⟨j,j.selection b hp hc,rfl,rfl,rfl⟩

theorem Native.selection (h : Native D) (e : Near tr (Xi.corrA R) (corrAO (restore D))) :
    Nonempty (LatticeGap.Selection R) := by
  obtain ⟨p,c,hp,hc,b⟩ := h.converges
  exact ⟨(b.joint hp hc e).selection b hp hc⟩

#print axioms MassBridge.Joint.selection
#print axioms MassBridge.Native.common
#print axioms MassBridge.Native.selection

end MassBridge
end
