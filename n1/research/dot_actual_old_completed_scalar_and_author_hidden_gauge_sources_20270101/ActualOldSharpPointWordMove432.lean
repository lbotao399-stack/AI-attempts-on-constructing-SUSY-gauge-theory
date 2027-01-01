import ActualOldSharpComplexPhysicalFunctionalMove432

/-! Literal point-word source requests of the original old
finite physical exterior algebra. A source at a genuine
ordered spin-site-color slot transforms to the actual
corresponding row of star V. No free inverse or assumed
basis sign; all native generator entries retained.
Source-only. -/
namespace XuGap
noncomputable section
open ActualFiniteSU2OverlapU01 SeaTranslations
open scoped BigOperators Matrix

def actualOldPointWordRequest432(r:ActualU1FiniteRegulator){k:ℕ}
    (s:Fin k→Slot r.geometry.n):ActualU1FiniteSourceRequest r where
  degree:=k
  rows:=fun _ j i=>if s j=i then 1 else 0

def actualOldPointWordMovedRequest432(r:ActualU1FiniteRegulator)(g:Symmetry r.geometry.n)
    {k:ℕ}(s:Fin k→Slot r.geometry.n):ActualU1FiniteSourceRequest r where
  degree:=k
  rows:=fun _ j i=>(star g.basis.V) (s j) i

theorem actualOldPointWordRowsMove432(r:ActualU1FiniteRegulator)(g:Symmetry r.geometry.n)
    {k:ℕ}(s:Fin k→Slot r.geometry.n)(U:r.gaugeConfig):
    (actualOldPointWordMovedRequest432 r g s).rows (g.move U)=
      actualOldSourceRowsMove432 g ((actualOldPointWordRequest432 r s).rows U):=by
  classical
  funext j i
  simp only [actualOldPointWordMovedRequest432,actualOldPointWordRequest432,
    actualOldSourceRowsMove432,ActualOldOrderedWordMixed432.sourceRightMul432,
    orderedMatrix,Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single (slotOrder r.geometry.n (s j))]
  · simp
  · intro a _ ha
    have hne:s j≠(slotOrder r.geometry.n).symm a:=by
      intro h
      apply ha
      simpa using (congrArg (slotOrder r.geometry.n) h).symm
    simp [hne]
  · simp

theorem actualOldSharpPointWordMove432(r:ActualU1FiniteRegulator)(g:Symmetry r.geometry.n)
    {k:ℕ}(s:Fin k→Slot r.geometry.n)(η:ℝ)(z:ℂ)
    (hCount:∀U:r.gaugeConfig,actualOldSharpCount432 η (g.move U)=actualOldSharpCount432 η U):
    actualOldSharpComplexPhysicalFunctional432 r (actualOldPointWordMovedRequest432 r g s) η z=
      actualOldSharpComplexPhysicalFunctional432 r (actualOldPointWordRequest432 r s) η z:=by
  apply actualOldSharpComplexPhysicalFunctionalMove432 r _ _ η z g rfl
  · intro U
    simpa using actualOldPointWordRowsMove432 r g s U
  · exact hCount

end
end XuGap
