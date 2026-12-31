import PairedWords.OrderedBasis

/-! Pair erasure cancels the two spin signs. Consequently the full contact ordering intertwines every move. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered
variable {tr : Trajectory} {k : ℕ}
open LatticeMove LatticeDag.Exchange
variable {n : ℕ} [NeZero n] (τ : Move n)

theorem stamp_pair (i : Slot n) (l : List (Slot n)) (j : Fin l.length) (z : ℂ) :
    (z * contact i l[j]) * stamp τ (l.eraseIdx j) =
      stamp τ (i::l) * (z * contact (τ.slot i) (τ.slot l[j])) := by
  rw [stamp_cons,stamp_erase τ l j j.isLt,← pair_move τ i l[j]]
  simp only [Fin.getElem_fin]
  ring

theorem orderWord_move (w : List (Slot n)) :
    τ.sub (orderWord w) = stamp τ w • orderWord (w.map τ.slot) := by
  induction w using orderWord.induct with
  | case1 => simp [orderWord,stamp]
  | case2 i l ih he =>
    have hi : τ.sub (FreeAlgebra.ι ℂ i) = τ.sgn i.1 • FreeAlgebra.ι ℂ (τ.slot i) :=
      FreeAlgebra.lift_ι_apply _ _
    rw [orderWord,List.map_cons,orderWord,map_sub,map_mul,hi,ih,smul_mul_smul_comm,
      map_sum,smul_sub,Finset.smul_sum,stamp_cons]
    congr 1
    refine Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun j => ?_
    rw [map_smul,he,smul_smul,smul_smul,List.eraseIdx_map]
    simp only [Fin.getElem_fin,List.getElem_map]
    congr 1
    exact stamp_pair τ i l j _

theorem order_move (X : Obs n) : order (τ.sub X) = τ.sub (order X) := by
  induction (mem_mon X) using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,rfl⟩ := hx
    rw [Move.sub,subst_mon,map_smul,order_mon,order_mon]
    exact (orderWord_move τ l).symm
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,hx,hy]
  | smul c x _ hx => simp only [map_smul,hx]

#print axioms PairedWords.stamp_pair
#print axioms PairedWords.orderWord_move
#print axioms PairedWords.order_move

end PairedWords
end
