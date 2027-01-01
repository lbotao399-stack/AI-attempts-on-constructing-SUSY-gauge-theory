import SeaDisk.AllPositive
import BoundaryWords.RightOrder
import BoundaryWords.OrderedPair

/-! Single Grassmann contractions anticommute, and commute with the full contact subtraction. -/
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

theorem cut_twice (f g : Slot n → ℂ) (w : List (Slot n)) :
    leftCut f (leftCut g (mon w)) = -leftCut g (leftCut f (mon w)) := by
  induction w with
  | nil => simp only [mon_nil,(cut_one _).1,map_zero,neg_zero]
  | cons i w h =>
    simp only [mon_cons,front_left,map_sub,map_smul,h,mul_neg]
    abel

theorem cut_anti (f g : Slot n → ℂ) (X : Obs n) :
    leftCut f (leftCut g X) = -leftCut g (leftCut f X) := by
  induction (mem_mon X) using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    exact cut_twice _ _ _
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,hx,hy,neg_add]
  | smul c x _ hx => simp only [map_smul,hx,smul_neg]

theorem cut_order_word (f : Slot n → ℂ) (w : List (Slot n)) :
    leftCut f (order (mon w)) = order (leftCut f (mon w)) := by
  induction w using orderWord.induct with
  | case1 => rw [mon_nil,ordered_unit,(cut_one _).1,map_zero]
  | case2 i w ih hs =>
    have t : leftCut f (order (leftCut (contact i) (mon w))) =
        order (leftCut f (leftCut (contact i) (mon w))) := by
      rw [front_mon,removeLetter]
      simp only [map_sum,map_smul,hs]
    rw [mon_cons,order_left,map_sub,front_left,ih,t,front_left,map_sub,map_smul,order_left,
      cut_anti f,map_neg]
    abel

theorem cut_order (f : Slot n → ℂ) (X : Obs n) :
    leftCut f (order X) = order (leftCut f X) := by
  induction (mem_mon X) using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    exact cut_order_word _ _
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,hx,hy]
  | smul c x _ hx => simp only [map_smul,hx]

#print axioms SeaDisk.cut_twice
#print axioms SeaDisk.cut_anti
#print axioms SeaDisk.cut_order_word
#print axioms SeaDisk.cut_order

end SeaDisk
end
