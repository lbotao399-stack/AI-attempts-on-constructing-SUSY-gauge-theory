import XuGap.ActualCommonRNOddRoster
noncomputable section
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
theorem actualRNOriginalOddAtom (A:ActualGroundAtom F) (hA:A.par=true)
    (hGround:S.cut 0 F.vacuum=F.vacuum):
    F.grade.sign (actualGroundAtomColumn [A] F.vacuum)= -actualGroundAtomColumn [A] F.vacuum:=by
  have hv:(S.input 0).includeBand F.vacuum=F.vacuum:=Subtype.ext hGround
  rw [actualGroundAtomColumn_apply,hv]
  change F.grade.sign ((F.smear A.i A.f).act F.vacuum)= -((F.smear A.i A.f).act F.vacuum:H)
  have hV:F.grade.core F.vacuum=F.vacuum:=Subtype.ext F.evenVacuum
  have hh:=F.odd_even A.i A.f F.vacuum
  change ((F.smear A.i A.f).act (F.grade.core F.vacuum):H)=F.grade.output (F.parity A.i) ((F.smear A.i A.f).act F.vacuum) at hh
  rw [hV,←show A.par=F.parity A.i from rfl,hA,Grading.output,if_pos rfl,ContinuousLinearMap.neg_apply] at hh
  simpa only [neg_neg] using congrArg Neg.neg hh.symm
#print axioms XuGap.actualRNOriginalOddAtom
end XuGap
