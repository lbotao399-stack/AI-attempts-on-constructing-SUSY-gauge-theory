import PairedWords.OrderedBasis

/-! Ordering a field keeps its parity, because every contraction removes two slots. -/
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
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem erasure_parity (l : List (Slot n)) (j : Fin l.length) :
    ((l.eraseIdx j).length : ZMod 2) = ((l.length + 1 : ℕ) : ZMod 2) := by
  have h : (l.eraseIdx j).length + 2 = l.length + 1 := by
    rw [List.length_eraseIdx,if_pos j.isLt]
    have hj := j.isLt
    omega
  rw [← h,Nat.cast_add,Nat.cast_ofNat,show (2 : ZMod 2) = 0 by decide,add_zero]

theorem orderWord_parity (l : List (Slot n)) :
    orderWord l ∈ Par n l.length := by
  induction l using orderWord.induct with
  | case1 =>
    rw [orderWord]
    exact Submodule.subset_span ⟨[],rfl,rfl⟩
  | case2 i l h hh =>
    rw [orderWord,List.length_cons]
    refine sub_mem ?_ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
    · rw [Nat.cast_add,Nat.cast_one,add_comm]
      exact Par.mul (Par.slot i) h
    · rw [← erasure_parity l j]
      exact hh j

theorem order_parity {p : ZMod 2} {X : Obs n} (h : X ∈ Par n p) :
    order X ∈ Par n p := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,rfl,rfl⟩ := hx
    rw [order_mon]
    exact orderWord_parity l
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

#print axioms PairedWords.erasure_parity
#print axioms PairedWords.orderWord_parity
#print axioms PairedWords.order_parity

end PairedWords
end
