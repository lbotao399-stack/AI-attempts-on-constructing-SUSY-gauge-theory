import ActualOldSharpOddEvenRawChargeRows432

/-! Exact actual row multiplication by native covariant
operator. Original centered overlap complement may be
inserted by this same right multiplication if it is the
registered physical source. Native linear and charge
anti-linear transformation do not change its numerical
operator or add contact/birth terms. Source-only. -/
namespace XuGap
noncomputable section
open ActualFiniteSU2OverlapU01 ActualU2SpinReality ActualU2VacuumSign SeaTranslations
  ActualOldOrderedWordMixed432
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

def actualOldNativeRowRight432 {k:ℕ}(f:Fin k→Slot n→ℂ)(A:Op n):
    Fin k→Slot n→ℂ:=fun j i=>
  sourceRightMul432 (fun j a=>f j ((slotOrder n).symm a)) (orderedMatrix A) j (slotOrder n i)

theorem actualOldNativeRowRightAssoc432 {k:ℕ}(f:Fin k→Slot n→ℂ)(A B:Op n):
    actualOldNativeRowRight432 (actualOldNativeRowRight432 f A) B=
      actualOldNativeRowRight432 f (A*B):=by
  funext j i
  unfold actualOldNativeRowRight432
  simp only [Equiv.apply_symm_apply]
  rw [actualOldSourceRightMulAssoc432,ordered_mul]

theorem actualOldNativeRowRightConj432 {k:ℕ}(f:Fin k→Slot n→ℂ)(A:Op n):
    (fun j i=>star (actualOldNativeRowRight432 f A j i))=
      actualOldNativeRowRight432 (fun j i=>star (f j i)) (A.map star):=by
  funext j i
  simp only [actualOldNativeRowRight432,sourceRightMul432,star_sum,star_mul,
    orderedMatrix,Matrix.map_apply]

theorem actualOldSourceRowsMoveRowRight432(g:Symmetry n){k:ℕ}
    (f:Fin k→Slot n→ℂ)(A B:Op n)(h:g.basis.actOp A=B):
    actualOldSourceRowsMove432 g (actualOldNativeRowRight432 f A)=
      actualOldNativeRowRight432 (actualOldSourceRowsMove432 g f) B:=by
  change actualOldNativeRowRight432 (actualOldNativeRowRight432 f A) (star g.basis.V)=
    actualOldNativeRowRight432 (actualOldNativeRowRight432 f (star g.basis.V)) B
  rw [actualOldNativeRowRightAssoc432,actualOldNativeRowRightAssoc432,←h]
  change _=actualOldNativeRowRight432 f (star g.basis.V*(g.basis.V*A*star g.basis.V))
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,g.basis.leftU,Matrix.one_mul]

theorem actualOldChargeAntiRowRight432 {k:ℕ}(f:Fin k→Slot n→ℂ)(A:Op n)
    (h:(A.map star)*J=J*A):
    actualOldChargeAntiSourceRow432 (actualOldNativeRowRight432 f A)=
      actualOldNativeRowRight432 (actualOldChargeAntiSourceRow432 f) A:=by
  change actualOldNativeRowRight432 (fun j i=>star (actualOldNativeRowRight432 f A j i)) (-J)=
    actualOldNativeRowRight432 (actualOldNativeRowRight432 (fun j i=>star (f j i)) (-J)) A
  rw [actualOldNativeRowRightConj432,actualOldNativeRowRightAssoc432,actualOldNativeRowRightAssoc432,
    Matrix.mul_neg,Matrix.neg_mul,h]

theorem actualOldChargeAntiMassiveComplement432(β:ℝ)(U:Config n)(h:gaugeDensity β U≠0)
    (m:ℝ){k:ℕ}(f:Fin k→Slot n→ℂ):
    actualOldChargeAntiSourceRow432 (actualOldNativeRowRight432 f (1-massive U m))=
      actualOldNativeRowRight432 (actualOldChargeAntiSourceRow432 f) (1-massive U m):=by
  apply actualOldChargeAntiRowRight432
  simp only [Matrix.map_sub,Matrix.map_one,sub_mul,mul_sub,Matrix.one_mul,Matrix.mul_one]
  rw [actual_massive_conj_J β U h m]

theorem actualOldSourceRowsMoveMassiveComplement432(g:Symmetry n)(U:Config n)
    (m:ℝ){k:ℕ}(f:Fin k→Slot n→ℂ):
    actualOldSourceRowsMove432 g (actualOldNativeRowRight432 f (1-massive U m))=
      actualOldNativeRowRight432 (actualOldSourceRowsMove432 g f) (1-massive (g.move U) m):=by
  apply actualOldSourceRowsMoveRowRight432
  rw [map_sub,g.basis.act_one,massive_move _ (g.wilson U) m]

end
end XuGap
