import PairedWords.LocalWords

/-! No contact joins two words whose site sets are disjoint. The remaining signs are the original position signs. -/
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
variable {n : ℕ} {S T : Set (Site n)}

theorem split_sum {B : Type} [AddCommMonoid B] {k s t : ℕ} (e : k = s+t) (f : Fin k → B) :
    ∑ i, f i = (∑ i : Fin s, f ⟨i.val,by omega⟩) + (∑ j : Fin t, f ⟨s+j.val,by omega⟩) := by
  subst k
  exact Fin.sum_univ_add f

theorem no_cross (h : Disjoint S T) {i j : Slot n} (ha : i.1 ∈ S) (hb : j.1 ∈ T) :
    contact i j = 0 := by
  have hh : i.1 ≠ j.1 := by
    intro he
    exact Set.disjoint_left.mp h (he ▸ ha) hb
  simp [contact,charge,liftSpin,hh]

theorem order_split (h : Disjoint S T) (p q : List (Slot n))
    (hp : confined S p) (hq : confined T q) :
    orderWord (p ++ q) = orderWord p * orderWord q := by
  induction p using orderWord.induct with
  | case1 => simp [orderWord]
  | case2 a l ih he =>
    have ha := hp a (by simp)
    have hl : confined S l := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    rw [List.cons_append,orderWord,orderWord,ih hl,sub_mul,mul_assoc,
      Finset.sum_mul,split_sum (show (l++q).length = l.length + q.length by simp)]
    congr 1
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
    swap
    ·
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [Fin.getElem_fin,List.getElem_append_right (Nat.le_add_right l.length j.val)]
      rw [no_cross h ha (hq _ (List.getElem_mem _)),mul_zero,zero_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.getElem_fin,List.getElem_append_left j.isLt,
      List.eraseIdx_append_of_lt_length j.isLt,smul_mul_assoc]
    rw [he j (fun i hi => hl i ((List.eraseIdx_sublist l j).subset hi))]

#print axioms PairedWords.split_sum
#print axioms PairedWords.no_cross
#print axioms PairedWords.order_split

end PairedWords
end
