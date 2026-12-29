import XuGap.ActualCommonGraphSmooth
import XuGap.ActualGroundWordCompression
noncomputable section
open Set
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hAtom:∀ y:Momentum,∀ A:F.fields univ,∃ B:F.fields univ,∀ v:S.resolution.smooth,
    S.translate y (A.val.act v)=B.val.act (S.translate y v))

variable (X:H→L[ℂ]H) (hX:GraphComm S.resolution.dense (F.fields univ) X)

include hDense hGround hAtom hX in
theorem actualCommonGraph_word (l:List (F.fields univ)) (v:S.resolution.smooth):
    X (actualSectorsWordAct F l v:H)=
      (actualSectorsWordAct F l ⟨X v,actualCommonGraph_smooth F hDense hGround hAtom X hX v⟩:H):=by
  induction l with
  | nil=>rfl
  | cons A l ih=>
    simp only [actualSectorsWordAct,Module.End.mul_apply]
    rw [actualCommonGraph_atom F hDense hGround hAtom X hX A]
    exact congrArg (fun w:S.resolution.smooth=>(A.val.act w:H)) (Subtype.ext ih)

include hDense hGround hAtom hX in
/-- The full actual bounded graph commutant restricts to the commutant
of every original literal ground word corner C_A=E A E. -/
theorem actualCommonGraph_corner (l:List (F.fields univ)):
    Commute X (actualGroundWordCorner F l):=by
  have hCut:Commute X (S.cut 0):=
    actualSectorsReadComm S X (actualCommonGraph_U F hDense hGround hAtom X hX) (energySymbol_bounded 0)
  apply ContinuousLinearMap.ext
  intro v
  let w:=(S.input 0).includeBand v
  have hw : (S.input 0).includeBand (X v)=
      (⟨X (w:H),actualCommonGraph_smooth F hDense hGround hAtom X hX w⟩:S.resolution.smooth):=by
    apply Subtype.ext
    change S.cut 0 (X v)=X (S.cut 0 v)
    exact congrArg (fun A:H→L[ℂ]H=>A v) hCut.eq.symm
  change X (actualGroundWordCorner F l v)=actualGroundWordCorner F l (X v)
  rw [actualGroundWordCorner_apply,actualGroundWordCorner_apply]
  rw [←ContinuousLinearMap.mul_apply,hCut.eq,ContinuousLinearMap.mul_apply,
    actualCommonGraph_word F hDense hGround hAtom X hX,hw]

#print axioms XuGap.actualCommonGraph_word
#print axioms XuGap.actualCommonGraph_corner
end XuGap
