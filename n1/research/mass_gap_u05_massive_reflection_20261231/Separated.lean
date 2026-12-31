import MassBridge.Covers

/-! A single compact region can be chosen with a positive distance between every pair of different slots. -/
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
open TopologicalSpace Metric
variable {ρ ε : ℝ}

def Apart (ρ ε : ℝ) (f : Tests k) : Prop :=
  (∀ j, tsupport (f j) ⊆ closedBall 0 ρ) ∧
    ∀ j j' : Fin k, j < j' → ∀ x ∈ tsupport (f j), ∀ y ∈ tsupport (f j'), ε ≤ ‖x-y‖

def OffDiagonal (f : Tests k) : Prop := ∃ ρ ε, 0 < ε ∧ Apart ρ ε f

theorem covered_apart (h : Apart ρ ε f) (he : 0 < ε) :
    ∃ c : CoverCode k, Fits (region c) f ∧
      ∀ g, Fits (region c) g → Apart (ρ+ε) (ε/2) g := by
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (show 0 < ε/8 by positivity)
  change radius m < ε/8 at hm
  choose s a b using fun j =>
    compact_patch ((isCompact_closedBall (0:E4) ρ).of_isClosed_subset isClosed_closure (h.1 j)) m
  refine ⟨(m,s),a,fun g hg => ⟨?_,?_⟩⟩
  · intro j x hx
    obtain ⟨y,hy,d⟩ := b j x (hg j hx)
    have t := mem_closedBall.mp (h.1 j hy)
    rw [mem_closedBall]
    linarith [dist_triangle x y 0,dist_comm x y]
  · intro j l jl x hx y hy
    obtain ⟨p,hp,a⟩ := b j x (hg j hx)
    obtain ⟨q,hq,b⟩ := b l y (hg l hy)
    have u := h.2 j l jl p hp q hq
    rw [← dist_eq_norm] at u ⊢
    linarith [dist_triangle p x q,dist_triangle x y q,dist_comm y q]

theorem apart_time (h : Adm ρ ε f) : Apart ρ ε f := by
  refine ⟨h.1,?_⟩
  intro j l jl x hx y hy
  have u := h.2 j l jl x hx y hy
  refine le_trans ?_ (PiLp.norm_apply_le (x-y) 0)
  rw [PiLp.sub_apply,Real.norm_eq_abs,le_abs]
  right
  linarith

#print axioms MassBridge.Apart
#print axioms MassBridge.OffDiagonal
#print axioms MassBridge.covered_apart
#print axioms MassBridge.apart_time

end MassBridge
end
