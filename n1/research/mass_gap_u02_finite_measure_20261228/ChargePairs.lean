import XuGap.PairedFrame

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Positive coordinate pairs for one site's charge matrix

The first six inputs enumerate the three colors of spins one and
zero, in that order. The next six enumerate spins two and three.
-/

def chargePairs : SlotPerm 12 where
  toFun := ![3,0,4,1,5,2,6,9,7,10,8,11]
  invFun := ![1,3,5,0,2,4,6,8,10,7,9,11]
  left_inv := by intro j; fin_cases j <;> rfl
  right_inv := by intro j; fin_cases j <;> rfl

def localSlot (j : Fin 12) : Fin 4 × Fin 3 := finProdFinEquiv.symm (chargePairs j)

theorem charge_entries :
    chargeSpin = !![0,-1,0,0;1,0,0,0;0,0,0,1;0,0,-1,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [chargeSpin,spinJ,gradingSpin,Matrix.mul_apply,Fin.sum_univ_succ]

theorem skew_charge (i j : Fin 4) : chargeSpin j i = -chargeSpin i j := by
  rw [charge_entries]
  fin_cases i <;> fin_cases j <;> norm_num

theorem local_pair (a b : Fin 12) (ha : Even a.val) (hb : b.val = a.val+1)
    (p : Fin 4 × Fin 3) :
    (if (localSlot a).2 = p.2 then chargeSpin (localSlot a).1 p.1 else 0) =
      if localSlot b = p then 1 else 0 := by
  have e : b = a+1 := by
    apply Fin.ext
    rw [Fin.val_add,Fin.val_one]
    omega
  subst b
  rw [charge_entries]
  obtain ⟨j,c⟩ := p
  obtain ⟨d,hd⟩ := ha
  fin_cases a <;> simp only [Fin.val_mk] at hd <;> try omega
  all_goals fin_cases j <;> fin_cases c <;> rfl

theorem skew_lifted_charge (n : ℕ) :
    Skew (orderedMatrix (charge (n := n))) := by
  intro i j
  unfold orderedMatrix charge liftSpin
  rw [skew_charge]
  split
  · next h =>
      rw [if_pos ⟨h.1.symm,h.2.symm⟩]
  · next h =>
      rw [if_neg (fun e => h ⟨e.1.symm,e.2.symm⟩),neg_zero]

#print axioms XuGap.OriginalMeasure.charge_entries
#print axioms XuGap.OriginalMeasure.skew_charge
#print axioms XuGap.OriginalMeasure.local_pair
#print axioms XuGap.OriginalMeasure.skew_lifted_charge

end XuGap.OriginalMeasure
