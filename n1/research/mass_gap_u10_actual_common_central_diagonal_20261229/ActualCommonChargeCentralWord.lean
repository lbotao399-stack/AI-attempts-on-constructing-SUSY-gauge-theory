import XuGap.ActualCommonChargeWord
noncomputable section
open Set
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (Z:H→L[ℂ]H)
  (hZ:ContinuousLinearMap.adjoint Z*Z=S.cut 0)
  (hComm:∀ l:List (ActualGroundAtom F),Commute Z (actualGroundAtomCorner l))
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (Q:Module.End ℂ S.resolution.smooth)
  (hLocal:∀ A:ActualGroundAtom F,∃ q:List (ActualGroundAtom F)→₀ℂ,
    ∀ v:S.resolution.smooth,
    Q (A.field.val.act v)=
      q.sum (fun l c=>c•actualGroundAtomAct l v)+
      (if A.par then -(A.field.val.act (Q v)) else A.field.val.act (Q v)))
  (hVac:Q F.vacuum=0)
  (hEta:Q ((S.input 0).includeBand (Z F.vacuum))=0)

include hLocal hVac hEta in
theorem actualCommonCharge_extension_word (l:List (ActualGroundAtom F)):
    actualGroundUnitaryExtend Z hZ hComm hDense hGround (Q (actualGroundAtomAct l F.vacuum):H)=
      (Q (actualGroundAtomAct l ((S.input 0).includeBand (Z F.vacuum))):H):=by
  obtain ⟨q,hq⟩:=actualCommonCharge_word Q hLocal l
  have hinc:(S.input 0).includeBand F.vacuum=F.vacuum:=Subtype.ext hGround
  have hl: (Q (actualGroundAtomAct l F.vacuum):H)=actualGroundEval (F:=F) (F.vacuum:H) q:=by
    rw [hq _ hVac,actualGroundEval,Finsupp.linearCombination_apply]
    simp only [Finsupp.sum,Submodule.coe_sum,Submodule.coe_smul,actualGroundAtomColumn_apply,hinc]
  have hr: (Q (actualGroundAtomAct l ((S.input 0).includeBand (Z F.vacuum))):H)=
      actualGroundEval (F:=F) (Z F.vacuum) q:=by
    rw [hq _ hEta,actualGroundEval,Finsupp.linearCombination_apply]
    simp only [Finsupp.sum,Submodule.coe_sum,Submodule.coe_smul,actualGroundAtomColumn_apply]
  rw [hl,actualGroundUnitaryExtend_eval,hr]

#print axioms XuGap.actualCommonCharge_extension_word
end XuGap
