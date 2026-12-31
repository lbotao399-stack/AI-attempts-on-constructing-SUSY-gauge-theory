import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Fintype.Pi

/-! Exact finite tensor-row composition on arbitrary many tensor slots.
The original rotateRaw takes vector rows on derivative/covariant tensor
slots and the spin row on the final odd slot. -/
noncomputable section
open scoped BigOperators
open Matrix
namespace RotationTensorRowsLite
variable {ι d R V : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [CommSemiring R]

abbrev Slots (ι d : Type*) := ι→d

def rowWeight (M : ι→Matrix d d R) (a b : Slots ι d) : R := ∏ i, M i (a i) (b i)

theorem row_mul (M N : ι→Matrix d d R) (a c : Slots ι d) :
    ∑ b : Slots ι d, rowWeight M a b*rowWeight N b c = rowWeight (fun i => M i*N i) a c := by
  simp only [rowWeight,Matrix.mul_apply,Fintype.prod_sum,←Finset.prod_mul_distrib]

variable [AddCommMonoid V] [Module R V]
theorem sum_smul_eq {α : Type*} (s : Finset α) (f : α→R) (v : V) :
    ∑ i ∈ s, f i • v = (∑ i ∈ s, f i) • v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,ih,add_smul]

def applyRows (M : ι→Matrix d d R) (v : Slots ι d→V) (a : Slots ι d) : V :=
  ∑ b : Slots ι d, rowWeight M a b • v b

theorem applyRows_mul (M N : ι→Matrix d d R) (v : Slots ι d→V) (a : Slots ι d) :
    applyRows M (applyRows N v) a = applyRows (fun i => M i*N i) v a := by
  unfold applyRows
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  rw [sum_smul_eq,row_mul]

variable [DecidableEq d]
omit [Fintype d] [DecidableEq ι] in
theorem row_one (a b : Slots ι d) : rowWeight (fun _ => (1 : Matrix d d R)) a b = if a=b then 1 else 0 := by
  classical
  by_cases h : a=b
  · subst b; simp [rowWeight]
  · obtain ⟨i,hi⟩ : ∃ i, a i≠b i := by
      by_contra! q; exact h (funext q)
    rw [if_neg h,rowWeight]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem applyRows_one (v : Slots ι d→V) (a : Slots ι d) :
    applyRows (fun _ => (1 : Matrix d d R)) v a=v a := by
  classical
  simp [applyRows,row_one]

#print axioms RotationTensorRowsLite.row_mul
#print axioms RotationTensorRowsLite.applyRows_mul
#print axioms RotationTensorRowsLite.row_one
#print axioms RotationTensorRowsLite.applyRows_one
end RotationTensorRowsLite
