import ActualOldSharpPointWordMove432

/-! Actual gauge-dependent physical matrix rows built from
literal finite old overlap/massive operator. Their exact
row transform is star V on the physical left output and
hence original source right action under gauge symmetry.
No independent q covariance for these concrete rows.
Source-only. -/
namespace XuGap
noncomputable section
open ActualFiniteSU2OverlapU01 SeaTranslations
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

def actualOldOperatorRowRequest432(r:ActualU1FiniteRegulator){k:ℕ}
    (s:Fin k→Slot r.geometry.n)(A:r.gaugeConfig→Op r.geometry.n):
    ActualU1FiniteSourceRequest r where
  degree:=k
  rows:=fun U j i=>A U (s j) i

def actualOldOperatorRowMovedRequest432(r:ActualU1FiniteRegulator)
    (g:Symmetry r.geometry.n){k:ℕ}(s:Fin k→Slot r.geometry.n)
    (A:r.gaugeConfig→Op r.geometry.n):ActualU1FiniteSourceRequest r where
  degree:=k
  rows:=fun U j i=>(star g.basis.V*A U) (s j) i

theorem actualOldOperatorRowMove432(r:ActualU1FiniteRegulator)(g:Symmetry r.geometry.n)
    {k:ℕ}(s:Fin k→Slot r.geometry.n)(A B:r.gaugeConfig→Op r.geometry.n)
    (h:∀U:r.gaugeConfig,g.basis.actOp (A U)=B (g.move U))(U:r.gaugeConfig):
    (actualOldOperatorRowMovedRequest432 r g s B).rows (g.move U)=
      actualOldSourceRowsMove432 g ((actualOldOperatorRowRequest432 r s A).rows U):=by
  have he:star g.basis.V*B (g.move U)=A U*star g.basis.V:=by
    rw [←h U]
    change star g.basis.V*(g.basis.V*A U*star g.basis.V)=_
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,g.basis.leftU,Matrix.one_mul]
  funext j i
  change (star g.basis.V*B (g.move U)) (s j) i=_
  rw [he,Matrix.mul_apply]
  unfold actualOldSourceRowsMove432 ActualOldOrderedWordMixed432.sourceRightMul432
  simp only [actualOldOperatorRowRequest432,orderedMatrix,Equiv.symm_apply_apply]
  exact (Equiv.sum_comp (slotOrder r.geometry.n).symm
    (fun a=>A U (s j) a*(star g.basis.V) a i)).symm

theorem actualOldSharpOperatorRowsMove432(r:ActualU1FiniteRegulator)(g:Symmetry r.geometry.n)
    {k:ℕ}(s:Fin k→Slot r.geometry.n)(A B:r.gaugeConfig→Op r.geometry.n)
    (h:∀U:r.gaugeConfig,g.basis.actOp (A U)=B (g.move U))
    (η:ℝ)(z:ℂ)(hCount:∀U:r.gaugeConfig,actualOldSharpCount432 η (g.move U)=actualOldSharpCount432 η U):
    actualOldSharpComplexPhysicalFunctional432 r (actualOldOperatorRowMovedRequest432 r g s B) η z=
      actualOldSharpComplexPhysicalFunctional432 r (actualOldOperatorRowRequest432 r s A) η z:=by
  apply actualOldSharpComplexPhysicalFunctionalMove432 r _ _ η z g rfl
  · intro U
    simpa using actualOldOperatorRowMove432 r g s A B h U
  · exact hCount

theorem actualOldSharpMassiveRowsMove432(r:ActualU1FiniteRegulator)(g:Symmetry r.geometry.n)
    {k:ℕ}(s:Fin k→Slot r.geometry.n)(m:ℝ)(η:ℝ)(z:ℂ)
    (hCount:∀U:r.gaugeConfig,actualOldSharpCount432 η (g.move U)=actualOldSharpCount432 η U):
    actualOldSharpComplexPhysicalFunctional432 r
      (actualOldOperatorRowMovedRequest432 r g s (fun U=>massive U m)) η z=
    actualOldSharpComplexPhysicalFunctional432 r
      (actualOldOperatorRowRequest432 r s (fun U=>massive U m)) η z:=
  actualOldSharpOperatorRowsMove432 r g s _ _ (fun U=>massive_move _ (g.wilson U) m) η z hCount

end
end XuGap
