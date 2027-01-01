import SeaDisk.ProductRule
import XuGap.AppendContact

/-! Choosing one varying factor in the ordered pair product. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped BigOperators
open Polynomial
variable {P Q : ℂ[X]} {z y : ℂ} {d k j : ℕ} {r : ℕ}
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix
variable {N : ℕ} [NeZero N]
open Equiv Finset
variable {A B : Kernel N} {f : Rows N k}

def singleChange (A B : Kernel N) (k : ℕ) (a : Fin r) (i : Fin N → Fin N) :=
  ∏ j : Fin r, if j = a then B (i (first N k j)) (i (second N k j))
                          else A (i (first N k j)) (i (second N k j))

theorem first_change (A B : Kernel N) (k r : ℕ) (i : Fin N → Fin N) :
    singleChange A B k (0 : Fin (r+1)) i =
    B (i (posAt N k)) (i (posAt N (k+1))) * pairs A (k+2) r i := by
  unfold singleChange pairs
  rw [Fin.prod_univ_succ,if_pos rfl]
  congr 1
  apply prod_congr rfl
  intro j _
  have e : k+2*j.succ.val = k+2+2*j.val := by
    change k+2*(j.val+1) = _
    omega
  simp only [if_neg (Fin.succ_ne_zero j),first,second,e]

def pairPoly (A B : Kernel N) (k r : ℕ) (i : Fin N → Fin N) :=
  ∏ j : Fin r, entry A B (i (first N k j)) (i (second N k j))

theorem pairPoly_eval (A B : Kernel N) (k r : ℕ) (i : Fin N → Fin N) (z : ℂ) :
    (pairPoly A B k r i).eval z = pairs (A + z • B) k r i := by
  simp only [pairPoly,eval_prod,entry,eval_add,eval_C,eval_mul,eval_X,pairs,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]

theorem pairPoly_rate (A B : Kernel N) (k r : ℕ) (i : Fin N → Fin N) (z : ℂ) :
    (derivative (pairPoly A B k r i)).eval z =
      ∑ a : Fin r, singleChange (A + z • B) B k a i := by
  rw [pairPoly,product_deriv]
  simp only [entry_derivative,eval_C,singleChange,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  simp only [entry,eval_add,eval_mul,eval_C,eval_X]

#print axioms SeaDisk.singleChange
#print axioms SeaDisk.first_change
#print axioms SeaDisk.pairPoly
#print axioms SeaDisk.pairPoly_eval
#print axioms SeaDisk.pairPoly_rate

end SeaDisk
end
