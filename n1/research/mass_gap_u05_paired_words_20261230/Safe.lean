import PairedWords.Margins
import PairedWords.Pointwise

/-! Common supported neighborhoods retain both separation margins and the original labels. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}

variable {D : Notes tr} {i : ℕ} {δ : ℝ} {A : Set Label} {V : Fin k → Label} {f : Fin k → Test}

def supportSpace (f : Fin k → Test) (δ : ℝ) (j : Fin k) : Submodule ℂ Test :=
  LatticeDag.ChargeWitness.supp (region (f j) (δ/4))

theorem mem_at (V : Fin k → Label) (f : Fin k → Test) (j : Fin k) :
    (V j,f j) ∈ wordAt V f := List.mem_ofFn.mpr ⟨j,rfl⟩

theorem safe_points (b : PointBound D i A) (hv : ∀ j, V j ∈ A)
    (hδ : 0 < δ) (hw : Inside tr i δ (wordAt V f)) (hs : (wordAt V f).Pairwise (Sep δ))
    (g : Fin k → Test) (hg : ∀ j, g j ∈ supportSpace f δ j) :
    ∃ C : ℝ, ∀ᶠ N in atTop, ‖wordO D.R D.z i N (wordAt V g)‖ ≤ C := by
  have hm (j : Fin k) : tsupport (g j) ⊆ region (f j) (δ/4) :=
    (supp_iff (region_compact (compact_support hw (mem_at V f j)) _).isClosed _).mp (hg j)
  refine b (δ/2) _ (by positivity) ?_ ?_ ?_
  · intro p hp
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
    exact hv j
  · intro p hp x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
    exact region_inside hw (mem_at V f j) (hm j hx)
  · apply List.pairwise_ofFn.mpr
    intro j l hjl x hx y hy
    exact region_sep (List.pairwise_ofFn.mp hs hjl) (hm j hx) (hm l hy)

#print axioms PairedWords.supportSpace
#print axioms PairedWords.mem_at
#print axioms PairedWords.safe_points

end PairedWords
end
