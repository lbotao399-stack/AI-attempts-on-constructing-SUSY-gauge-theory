import PairedWords.CloverBox

/-! One-step support and exact dependence on the two link matrices, including the antiperiodic signs. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {S T : Set (Site n)}
open LatticeMove XuGap.ActualMicroscopicRowsU01
variable {D r : ℕ} {x y z : Site n} {U V : Config n}

theorem near_hop {i j : Slot n} (U : Config n) (μ : Fin 4)
    (h : wilsonDiff U μ i j ≠ 0) : j.1 ∈ patch i.1 1 := by
  by_cases e : j.1 = advance i.1 μ
  · rw [e]
    exact patch_forward _ _
  by_cases p : i.1 = advance j.1 μ
  · rw [p]
    simpa only [LatticeMove.retreat_advance] using patch_back (advance j.1 μ) μ
  simp [wilsonDiff,Matrix.star_apply,shift,e,p] at h

theorem step_local {i j : Slot n} (h : OnLinks (patch i.1 D) U V) (hd : 1 ≤ D)
    (μ : Fin 4) : wilsonDiff U μ i j = wilsonDiff V μ i j := by
  have e : shift U μ i j = shift V μ i j := by simp only [shift,h.out hd]
  have f : shift U μ j i = shift V μ j i := by
    by_cases t : i.1 = advance j.1 μ
    · have g := h.back hd μ
      rw [t,LatticeMove.retreat_advance] at g
      simp only [shift,g]
    · simp [shift,t]
  simp only [wilsonDiff,Matrix.smul_apply,Matrix.sub_apply,Matrix.star_apply,e,f]

#print axioms PairedWords.near_hop
#print axioms PairedWords.step_local

end PairedWords
end
