import BoundaryWords.Reordering
import XuGap.ActualU2SpinReality

/-! The right creation identity keeps the full Wick contraction on the original free algebra. -/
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

theorem opposite (i j : Slot n) : contact j i = -contact i j :=
  congrArg (fun A : Op n => A i j) XuGap.ActualU2SpinReality.charge_transpose

theorem order_last (i : Slot n) (w : List (Slot n)) :
    order (mon w * FreeAlgebra.ι ℂ i) =
      order (mon w) * FreeAlgebra.ι ℂ i - order (rearCut (contact i) (mon w)) := by
  induction w using orderWord.induct with
  | case1 =>
    rw [mon_nil,(cut_one _).2,map_zero,sub_zero]
    have g : order (1 : Obs n) = 1 := by rw [← mon_nil,order_mon,orderWord,mon_nil]
    rw [g,one_mul,← mul_one (FreeAlgebra.ι ℂ i),order_left,g,(cut_one _).1,map_zero,sub_zero]
  | case2 j l ih he =>
    have t : order (leftCut (contact j) (mon l) * FreeAlgebra.ι ℂ i) =
        order (leftCut (contact j) (mon l)) * FreeAlgebra.ι ℂ i -
        order (rearCut (contact i) (leftCut (contact j) (mon l))) := by
      rw [front_mon,removeLetter]
      simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,he,smul_sub,Finset.sum_sub_distrib]
    rw [mon_cons,mul_assoc,order_left,ih,front_last,map_add,t,map_smul,
      order_left,rear_cons,map_sub,order_left,cuts_commute,map_smul,opposite j i,
      mul_neg,neg_smul,mul_sub,sub_mul,mul_assoc]
    abel

theorem order_right (i : Slot n) (X : Obs n) :
    order (X * FreeAlgebra.ι ℂ i) =
      order X * FreeAlgebra.ι ℂ i - order (rearCut (contact i) X) := by
  induction (mem_mon X) using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    exact order_last _ _
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [add_mul,map_add,hx,hy]
    abel
  | smul c x _ hx => simp only [smul_mul_assoc,map_smul,hx,smul_sub]

#print axioms BoundaryWords.opposite
#print axioms BoundaryWords.order_last
#print axioms BoundaryWords.order_right

end BoundaryWords
end
