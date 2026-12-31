import BoundaryWords.ReducedCut

/-! Left and signed rear contractions commute on the full free algebra. The original recursive contact ordering is a left creation rule. -/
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
open LatticeMove PairedWords
open scoped Matrix ComplexConjugate
variable {n : ℕ} [NeZero n] {i j : Slot n} {X Y : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {μ : Fin 4}

theorem cut_one (f : Slot n → ℂ) : leftCut f 1 = 0 ∧ rearCut f 1 = 0 := by
  rw [← mon_nil,rear_mon,front_mon]
  simp [removeLetter]

theorem cuts_commute (f g : Slot n → ℂ) (w : List (Slot n)) :
    leftCut f (rearCut g (mon w)) = rearCut g (leftCut f (mon w)) := by
  induction w with
  | nil => rw [mon_nil,(cut_one g).2,(cut_one f).1,map_zero,map_zero]
  | cons i w ih =>
    rw [mon_cons,rear_cons,map_sub,map_smul,front_left,ih,front_left,map_sub,
      map_smul,rear_short]
    abel

theorem order_left (i : Slot n) (X : Obs n) :
    order (FreeAlgebra.ι ℂ i * X) =
      FreeAlgebra.ι ℂ i * order X - order (leftCut (contact i) X) := by
  induction (mem_mon X) using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    rw [← mon_cons,order_mon,orderWord,front_mon,removeLetter]
    simp only [map_sum,map_smul,order_mon]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [mul_add,map_add,hx,hy]
    abel
  | smul c x _ hx => simp only [mul_smul_comm,map_smul,hx,smul_sub]

#print axioms BoundaryWords.cut_one
#print axioms BoundaryWords.cuts_commute
#print axioms BoundaryWords.order_left

end BoundaryWords
end
