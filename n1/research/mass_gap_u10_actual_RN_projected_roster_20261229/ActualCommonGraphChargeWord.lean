import XuGap.ActualCommonGraphGradeFull
import XuGap.ActualCommonCentralPhysicalCharges
noncomputable section
open Set
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
  (X:H→L[ℂ]H)
  (hX:GraphComm S.resolution.dense (F.fields univ) X)
  (Q:Module.End ℂ S.resolution.smooth)
  (hLocal:ActualLocalChargeAction F Q)
  (hVac:Q F.vacuum=0)
  (hEta:Q ((S.input 0).includeBand (X F.vacuum))=0)

include hDense hGround hTrans hX hLocal hVac hEta in
theorem actualCommonGraph_chargeAtom (l:List (ActualGroundAtom F)):
    X (Q (actualGroundAtomAct l F.vacuum):H)=
      (Q (actualGroundAtomAct l ((S.input 0).includeBand (X F.vacuum))):H):=by
  obtain ⟨q,hq⟩:=actualCommonCharge_word Q hLocal l
  have hinc:(S.input 0).includeBand F.vacuum=F.vacuum:=Subtype.ext hGround
  have hl: (Q (actualGroundAtomAct l F.vacuum):H)=actualGroundEval (F:=F) (F.vacuum:H) q:=by
    rw [hq _ hVac,actualGroundEval,Finsupp.linearCombination_apply]
    simp only [Finsupp.sum,Submodule.coe_sum,Submodule.coe_smul,actualGroundAtomColumn_apply,hinc]
  have hr: (Q (actualGroundAtomAct l ((S.input 0).includeBand (X F.vacuum))):H)=
      actualGroundEval (F:=F) (X F.vacuum) q:=by
    rw [hq _ hEta,actualGroundEval,Finsupp.linearCombination_apply]
    simp only [Finsupp.sum,Submodule.coe_sum,Submodule.coe_smul,actualGroundAtomColumn_apply]
  rw [hl,actualCommonGraph_eval hDense hGround hTrans X hX,hr]

include hDense hGround hTrans hX hLocal hVac hEta in
theorem actualCommonGraph_chargeWord (l:List (F.fields univ)):
    X (Q (F.word l):H)=
      (Q (actualSectorsWordAct F l ((S.input 0).includeBand (X F.vacuum))):H):=by
  obtain ⟨q,hq⟩:=actualGroundAtom_word_surjective F l
  have h:=actualCommonGraph_chargeAtom hDense hGround hTrans X hX Q hLocal hVac hEta q
  simp only [actualGroundAtomAct,hq,actualSectorsWord_vacuum] at h
  exact h

#print axioms XuGap.actualCommonGraph_chargeAtom
#print axioms XuGap.actualCommonGraph_chargeWord
end XuGap
