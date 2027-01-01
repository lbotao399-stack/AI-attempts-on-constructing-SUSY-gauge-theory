import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Finite colour expansion of a genuinely ordered word in
a noncommutative complex algebra, no artificial permutation. -/
noncomputable section
open scoped BigOperators
namespace WeightTurn
variable {A:Type*}[Ring A][Algebra ℂ A]
variable {C:Type*}[Fintype C]

def actualOldOrderedTensorWord432 {n:ℕ}(f:Fin n→A):A:=(List.ofFn f).prod

theorem actualOldOrderedTensorWord_expand432 (n:ℕ)(f:Fin n→C→A)(a:Fin n→C→ℂ):
    actualOldOrderedTensorWord432 (fun i=>∑c,a i c • f i c)=
      ∑v:Fin n→C,(∏i,a i (v i)) • actualOldOrderedTensorWord432 (fun i=>f i (v i)):=by
  induction n with
  | zero =>
    simp [actualOldOrderedTensorWord432]
  | succ n ih =>
    let E: C×(Fin n→C)≃(Fin (n+1)→C):=Fin.consEquiv (fun _=>C)
    rw [←E.sum_comp]
    rw [Fintype.sum_prod_type]
    unfold actualOldOrderedTensorWord432
    rw [List.ofFn_succ,List.prod_cons]
    simp only [List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ]
    have ht:=ih (fun i=>f i.succ) (fun i=>a i.succ)
    unfold actualOldOrderedTensorWord432 at ht
    rw [ht,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    simp only [E,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul]
end WeightTurn
#print axioms WeightTurn.actualOldOrderedTensorWord_expand432
