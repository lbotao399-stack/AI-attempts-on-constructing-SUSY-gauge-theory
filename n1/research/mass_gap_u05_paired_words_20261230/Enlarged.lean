import PairedWords.Spacing

/-! A shifted stencil does not cross the periodic seam. Subtract the same displacement at both ends. -/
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
open LatticeMove
variable {tr : Trajectory} {i N d : ℕ} {p q : Mark} {l : Word} {δ : ℝ}
variable {D : Notes tr}

variable {v : E4} {y : Site (tr.size i N)}

theorem stencil_position (hd : 0 < δ) (hw : Inside tr i δ l) (hp : p ∈ l)
    (hs : Small tr N d δ) (hv : ‖v‖ ≤ δ/8)
    (hy : y ∈ stencil tr i N (shiftT v p.2) d) :
    tr.pos i N y - v ∈ region p.2 (δ/4) := by
  obtain ⟨x,hx,u,hu,rfl⟩ := hy
  have hr := shiftT_supp hx
  have he := hs u hu
  have hnear : tr.pos i N x + latticeVec tr N u ∈ region p.2 (δ/4) := by
    refine ⟨_,hr,v + latticeVec tr N u,?_,by abel_nf⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith [norm_add_le v (latticeVec tr N u)]
  rw [site_add u x (fun j => (region_inside hw hp hnear j).trans_lt (by linarith))]
  refine ⟨_,hr,latticeVec tr N u,?_,by abel_nf⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  linarith

theorem stencil_disjoint (hd : 0 < δ) (hw : Inside tr i δ l) (hp : p ∈ l) (hq : q ∈ l)
    (h : Sep δ p q) (hs : Small tr N d δ) (hv : ‖v‖ ≤ δ/8) :
    Disjoint (stencil tr i N (shiftT v p.2) d) (stencil tr i N (shiftT v q.2) d) := by
  refine Set.disjoint_left.mpr fun y hy hy' => ?_
  have e := region_sep h (stencil_position hd hw hp hs hv hy) (stencil_position hd hw hq hs hv hy')
  rw [sub_self,norm_zero] at e
  linarith

#print axioms PairedWords.stencil_position
#print axioms PairedWords.stencil_disjoint

end PairedWords
end
