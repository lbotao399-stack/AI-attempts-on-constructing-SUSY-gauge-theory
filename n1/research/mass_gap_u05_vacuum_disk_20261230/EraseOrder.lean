import SeaDisk.Erase

/-! Contact subtraction respects the exterior ideal. This allows exchanging a pair anywhere under a single global ordering. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open BoundaryWords ThermalWords PairedWords TwistedVacuum
variable {n : ℕ} [NeZero n] {i j : Slot n} {X Y Z : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {k l r : ℕ}

theorem cut_crossed (f : Slot n → ℂ) (i j : Slot n) (X : Obs n) :
    leftCut f (crossed i j X) = crossed i j (leftCut f X) := by
  simp only [crossed,letter,map_add,front_left,mul_sub,mul_smul_comm]
  abel

theorem Erased.cut (f : Slot n → ℂ) (h : Erased X) : Erased (leftCut f X) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | plus _ _ e g => rw [map_add]; exact e.plus g
  | scale c _ e => rw [map_smul]; exact e.scale c
  | front i t e => rw [letter,front_left]; exact (t.scale _).sub (e.front _)
  | pair i j X => rw [cut_crossed]; exact .pair _ _ _

theorem order_crossed (i j : Slot n) (X : Obs n) :
    order (crossed i j X) = crossed i j (order X) := by
  simp only [crossed,letter,map_add,order_left,front_left,map_sub,map_smul,mul_sub]
  rw [opposite i j,neg_smul,cut_anti (contact i),map_neg]
  abel

theorem Erased.ordered (h : Erased X) : Erased (order X) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | plus _ _ e g => rw [map_add]; exact e.plus g
  | scale c _ e => rw [map_smul]; exact e.scale c
  | front i _ e => rw [letter,order_left,← cut_order]; exact (e.front i).sub (e.cut _)
  | pair i j X => rw [order_crossed]; exact .pair _ _ _

#print axioms SeaDisk.cut_crossed
#print axioms SeaDisk.Erased.cut
#print axioms SeaDisk.order_crossed
#print axioms SeaDisk.Erased.ordered

end SeaDisk
end
