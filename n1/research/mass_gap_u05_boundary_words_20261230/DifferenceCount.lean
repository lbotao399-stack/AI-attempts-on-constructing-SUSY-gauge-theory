import BoundaryWords.Offsets

/-! The label cost stays constant under each step in the product rule. The number of test differences increases by one. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeMove PairedWords ThermalWords
variable {tr : Trajectory} {μ : Fin 4} {i N k j d : ℕ}
variable {x v : E4} {φ ψ : Test} {r a : ℝ}
variable {γ : List (Fin 4)} {T : Finset (List (Fin 4))}
variable {M : ℕ → ℝ} {D : Notes tr} {z : Constants}
variable {K : Label → ℕ} {V : Label} {w p q : Word}
variable {A B L : SeriesWord} {u : ShiftedMark} {b e : ℕ}

def costOf (K : Label → ℕ) (L : SeriesWord) : ℕ :=
  (L.map (fun u => K u.base.1 + 1)).sum

def depth (L : SeriesWord) : ℕ := (L.map ShiftedMark.degree).sum

def progressed (L : SeriesWord) : SeriesWord := L.map advanceMark

theorem cost_cons (K : Label → ℕ) (u : ShiftedMark) (L : SeriesWord) :
    costOf K (u::L) = (K u.base.1 + 1) + costOf K L := by simp [costOf]

theorem depth_cons (u : ShiftedMark) (L : SeriesWord) :
    depth (u::L) = u.degree + depth L := by simp [depth]

theorem cost_progress (K : Label → ℕ) (L : SeriesWord) :
    costOf K (progressed L) = costOf K L := by
  rw [costOf,costOf,progressed,List.map_map]
  rfl

theorem depth_progress (L : SeriesWord) : depth (progressed L) = depth L := by
  rw [depth,depth,progressed,List.map_map]
  rfl

theorem cost_step (K : Label → ℕ) (A B : SeriesWord) (u : ShiftedMark) :
    costOf K (A ++ differ u :: progressed B) = costOf K (A ++ u :: B) := by
  simp [costOf,progressed,Function.comp_def,differ,advanceMark]

theorem depth_step (A B : SeriesWord) (u : ShiftedMark) :
    depth (A ++ differ u :: progressed B) = depth (A ++ u :: B) + 1 := by
  have a (L : SeriesWord) : depth (A ++ L) = depth A + depth L := by simp [depth]
  rw [a,a (u::B),depth_cons,depth_cons,depth_progress]
  simp only [differ]
  omega

theorem progress_eval (v : E4) (j : ℕ) (L : SeriesWord) :
    shifted v j (progressed L) = shifted v (j+1) L := by
  simp only [shifted,progressed,List.map_map]
  exact List.map_congr_left (fun a _ => sampled_step v j a)

#print axioms BoundaryWords.costOf
#print axioms BoundaryWords.depth
#print axioms BoundaryWords.progressed
#print axioms BoundaryWords.cost_cons
#print axioms BoundaryWords.depth_cons
#print axioms BoundaryWords.cost_progress
#print axioms BoundaryWords.depth_progress
#print axioms BoundaryWords.cost_step
#print axioms BoundaryWords.depth_step
#print axioms BoundaryWords.progress_eval

end BoundaryWords
end
