import XuGap.ActualGroundUnitaryExtensionSmooth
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

theorem actualGroundUnitaryExtend_atomWord (l:List (F.fields univ)):
    actualGroundUnitaryExtend Z hZ hComm hDense hGround (F.word l:H)=
      (actualSectorsWordAct F l ((S.input 0).includeBand (Z F.vacuum)):H):=by
  have hinc:(S.input 0).includeBand F.vacuum=F.vacuum:=Subtype.ext hGround
  obtain ⟨q,hq⟩:=actualGroundAtom_word_surjective F l
  have ha:actualGroundAtomColumn q F.vacuum=(F.word l:H):=by
    rw [actualGroundAtomColumn_apply,hinc,actualGroundAtomAct,hq,actualSectorsWord_vacuum]
  rw [←ha,actualGroundUnitaryExtend_column,actualGroundAtomColumn_apply,actualGroundAtomAct,hq]

theorem actualGroundUnitaryExtend_backWord (A:F.fields univ) (q:List (F.fields univ)):
    actualGroundUnitaryExtend Z hZ hComm hDense hGround (A.val.back (F.word q):H)=
      (A.val.back (actualSectorsWordAct F q ((S.input 0).includeBand (Z F.vacuum))):H):=by
  obtain ⟨a,ha⟩:=actualGroundAtom_field_surjective F A
  have hb: (a.back.field).val.act=A.val.back:=by rw [ActualGroundAtom.backAct,ha]
  have hL: (F.word (a.back.field::q):H)=(A.val.back (F.word q):H):=by
    rw [←actualSectorsWord_vacuum,actualSectorsWordAct,Module.End.mul_apply,hb,actualSectorsWord_vacuum]
  rw [←hL,actualGroundUnitaryExtend_atomWord,actualSectorsWordAct,Module.End.mul_apply,hb]

#print axioms XuGap.actualGroundUnitaryExtend_atomWord
#print axioms XuGap.actualGroundUnitaryExtend_backWord
end XuGap
