import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
/-! Actual alias-wise graph X_l and scalar spin-blind t_l
compressed on true same alias roster. No independent graph
kernel; D X U equals exact sum_l reflected t_l² X_l.
Both signs use the same literal finite alias labels. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

variable {A:Type*}[Fintype A][DecidableEq A]

def actualOldOrdinaryAliasGraphDiag432(X:A→Matrix (Fin 2) (Fin 2) ℂ):
    Matrix (A×Fin 2) (A×Fin 2) ℂ:=
  fun a b=>if a.1=b.1 then X a.1 a.2 b.2 else 0

def actualOldOrdinaryAliasGraphUp432(t:A→ℂ):
    Matrix (A×Fin 2) (Fin 2) ℂ:=
  fun a b=>if a.2=b then t a.1 else 0

def actualOldOrdinaryAliasGraphDown432(t:A→ℂ):
    Matrix (Fin 2) (A×Fin 2) ℂ:=
  fun a b=>if a=b.2 then t b.1 else 0

theorem actualOldOrdinaryAliasDiagUp432(X:A→Matrix (Fin 2) (Fin 2) ℂ)(t:A→ℂ)
    (l:A)(i j:Fin 2):
    (actualOldOrdinaryAliasGraphDiag432 X*actualOldOrdinaryAliasGraphUp432 t) (l,i) j=
      X l i j*t l:=by
  unfold actualOldOrdinaryAliasGraphDiag432 actualOldOrdinaryAliasGraphUp432
  simp only [Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single l]
  · simp only [if_pos rfl]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk;simp [hk]
    · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

theorem actualOldOrdinaryAliasGraphCompression432(X:A→Matrix (Fin 2) (Fin 2) ℂ)(t:A→ℂ):
    actualOldOrdinaryAliasGraphDown432 t*actualOldOrdinaryAliasGraphDiag432 X*
      actualOldOrdinaryAliasGraphUp432 t=∑l,t l^2 • X l:=by
  rw [Matrix.mul_assoc]
  ext i j
  unfold actualOldOrdinaryAliasGraphDown432
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  -- Re-enter the exact actual inner product before summing over aliases.
  change (∑l:A,∑k:Fin 2,(if i=k then t l else 0)*
    (actualOldOrdinaryAliasGraphDiag432 X*actualOldOrdinaryAliasGraphUp432 t) (l,k) j)=_
  simp_rw [actualOldOrdinaryAliasDiagUp432]
  apply Finset.sum_congr rfl;intro l _
  rw [Finset.sum_eq_single i]
  · simp;ring
  · intro k _ hk;simp [Ne.symm hk]
  · simp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAliasDiagUp432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAliasGraphCompression432
