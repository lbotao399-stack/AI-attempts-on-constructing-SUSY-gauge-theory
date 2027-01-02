import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lean.Elab.Tactic.Omega

/-! The literal centered rectangle integer-offset roster, not a fitted
sample estimate. Reflection of each coordinate preserves the original
full enumeration and negates its lift. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
def actualAffinePatchReflect432(P:ℕ):(Fin 4→Fin (2*P+1))≃(Fin 4→Fin (2*P+1)) where
  toFun q:=fun j=>(q j).rev
  invFun q:=fun j=>(q j).rev
  left_inv q:=by funext j; simp
  right_inv q:=by funext j; simp

theorem actualAffinePatchReflectOffset432(P:ℕ)(q:Fin 4→Fin (2*P+1))(j:Fin 4):
    (((actualAffinePatchReflect432 P q j).val:ℤ)-(P:ℤ))=-(((q j).val:ℤ)-(P:ℤ)):=by
  change (((q j).rev.val:ℤ)-(P:ℤ))=_
  rw [Fin.val_rev]
  have h:=(q j).isLt
  omega

theorem actualAffinePatchOffsetMean432(P:ℕ)(j:Fin 4):
    (∑q:Fin 4→Fin (2*P+1),(((q j).val:ℤ)-(P:ℤ)))=0:=by
  have h:=Equiv.sum_comp (actualAffinePatchReflect432 P)
    (fun q:Fin 4→Fin (2*P+1)=>((q j).val:ℤ)-(P:ℤ))
  simp_rw [actualAffinePatchReflectOffset432] at h
  rw [Finset.sum_neg_distrib] at h
  omega
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualAffinePatchOffsetMean432
