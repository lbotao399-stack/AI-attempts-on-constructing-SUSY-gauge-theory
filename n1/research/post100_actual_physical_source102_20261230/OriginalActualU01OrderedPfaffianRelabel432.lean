import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Algebra.BigOperators.Fin
open Matrix Equiv
open scoped BigOperators
noncomputable section
namespace U08OrigOrder
open XuGap.ActualFiniteSU2OverlapU01

/-- Exact literal body of author Paper.pfaffian, specialized to this paired order. -/
def pairedPermSum (r : ℕ) (e : Fin r × Bool ≃ Fin (2*r))
    (A : Matrix (Fin (2*r)) (Fin (2*r)) ℂ) : ℂ :=
  ∑ s : Perm (Fin r × Bool), (Perm.sign s : ℤ) *
    ∏ i, A (e (s (i,false))) (e (s (i,true)))

def pairOrder (r : ℕ) : Fin r × Bool ≃ Fin (2*r) :=
  ((Equiv.prodCongr (Equiv.refl (Fin r)) finTwoEquiv.symm).trans finProdFinEquiv).trans
    (finCongr (Nat.mul_comm r 2))

theorem pairOrder_false (r : ℕ) (i : Fin r) : (pairOrder r (i,false)).val = 2*i.val := by
  simp [pairOrder,finProdFinEquiv,finTwoEquiv]

theorem pairOrder_true (r : ℕ) (i : Fin r) : (pairOrder r (i,true)).val = 2*i.val+1 := by
  simp [pairOrder,finProdFinEquiv,finTwoEquiv,Nat.add_comm]

theorem ordered_normalization (r : ℕ) (A : Matrix (Fin (2*r)) (Fin (2*r)) ℂ) :
    pfaffianOrdered (2*r) A =
      pairedPermSum r (pairOrder r) A / ((2:ℂ)^r*(Nat.factorial r:ℂ)) := by
  classical
  cases r with
  | zero =>
    simp [pfaffianOrdered,orderedWord,pairedPermSum]
  | succ r =>
    have hn : 2*(r+1) ≠ 0 := by omega
    have ht : 0 ≤ 2*(r+1) ∧ (2*(r+1)-0)%2=0 := ⟨by omega,by omega⟩
    have hd : (2*(r+1)-0)/2=r+1 := by omega
    unfold pfaffianOrdered orderedWord pairedPermSum
    rw [dif_neg hn,if_pos ht]
    simp only [hd,Fin.prod_univ_zero,mul_one]
    congr 1
    rw [← ((pairOrder (r+1)).permCongr).sum_comp]
    apply Finset.sum_congr rfl
    intro s _
    rw [Equiv.Perm.sign_permCongr]
    apply congrArg (fun z : ℂ => ((Perm.sign s : ℤ):ℂ) * z)
    rw [← ((finCongr hd).symm).prod_comp]
    refine Finset.prod_congr rfl ?_
    intro i _
    have h0 : 2*i.val < 2*(r+1) := by have := i.isLt; omega
    have h1 : 2*i.val + 1 < 2*(r+1) := by have := i.isLt; omega
    have e0 : (⟨(0+2*i.val)%(2*(r+1)),Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩ : Fin (2*(r+1))) =
        pairOrder (r+1) (i,false) := by
      apply Fin.ext
      simp [Nat.mod_eq_of_lt h0,pairOrder_false]
    have e1 : (⟨(0+2*i.val+1)%(2*(r+1)),Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩ : Fin (2*(r+1))) =
        pairOrder (r+1) (i,true) := by
      apply Fin.ext
      simp [Nat.mod_eq_of_lt h1,pairOrder_true]
    simp only [finCongr_symm_apply_coe]
    rw [e0,e1]
    simp


#print axioms U08OrigOrder.pairOrder_false
#print axioms U08OrigOrder.pairOrder_true
#print axioms U08OrigOrder.ordered_normalization
end U08OrigOrder
