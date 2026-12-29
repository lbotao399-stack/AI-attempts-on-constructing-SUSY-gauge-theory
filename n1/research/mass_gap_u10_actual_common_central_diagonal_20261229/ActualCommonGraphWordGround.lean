import XuGap.ActualSectorsPureFromRankOne
noncomputable section
open Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))

include hDense in
/-- A true graph commutant is exactly the original word action on its
ground state image, even without rank one. No assumption on X preserving
the smooth domain is needed here. -/
theorem actualCommonGraphWord_ground
    (X:H→L[ℂ]H)
    (hX:GraphComm S.resolution.dense (F.fields univ) X)
    (η:S.resolution.smooth) (hη:(η:H)=X F.vacuum)
    (l:List (F.fields univ)):
    X (F.word l:H)=(actualSectorsWordAct F l η:H):=by
  apply sub_eq_zero.mp
  refine actualSectorsWord_innerDetect F hDense _ ?_
  intro q
  have e:=actualSectorsWord_weakComm F X hX l (F.word q) F.vacuum
  have eb := congrArg conj (actualSectorsWord_formal F l (F.word q) η)
  simp only [inner_conj_symm] at eb
  rw [actualSectorsWord_vacuum,←hη,←eb] at e
  rw [inner_sub_right,e,sub_self]

#print axioms XuGap.actualCommonGraphWord_ground
end XuGap
