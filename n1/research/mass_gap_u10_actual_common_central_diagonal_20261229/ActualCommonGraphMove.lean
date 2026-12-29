import XuGap.ActualCommonGraphWordGround
import XuGap.ActualJointMeasureCharacters
import XuGap.RealCutoff
noncomputable section
open Set
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hAtom:∀ y:Momentum,∀ A:F.fields univ,∃ B:F.fields univ,∀ v:S.resolution.smooth,
    S.translate y (A.val.act v)=B.val.act (S.translate y v))

include hDense hGround hAtom in
/-- Original Sectors2(c) BEFORE choosing rank-one fibers: any bounded
actual field graph commutant commutes with all physical translations. -/
theorem actualCommonGraph_move (X:H→L[ℂ]H)
    (hX:GraphComm S.resolution.dense (F.fields univ) X)
    (y:Momentum):Commute X (S.move y):=by
  have hg:=actualSectorsComm_ground F hDense hGround hAtom X hX
  let η: S.resolution.smooth := (S.input 0).includeBand (X F.vacuum)
  have hη:(η:H)=X F.vacuum:=hg
  have hηg:S.cut 0 (η:H)=(η:H):=by rw [hη,hg]
  have hvac:S.translate y F.vacuum=F.vacuum:=Subtype.ext (S.fixed_of_ground hGround (splitPosition y))
  have heta:S.translate y η=η:=Subtype.ext (S.fixed_of_ground hηg (splitPosition y))
  have hw(l:List (F.fields univ)):X (S.move y (F.word l:H))=S.move y (X (F.word l:H)):=by
    obtain ⟨q,hq⟩:=actualSectorsWordAct_covariant F hAtom y l
    have h1: S.move y (F.word l:H)=(F.word q:H):=by
      have h:=hq F.vacuum
      rw [hvac,actualSectorsWord_vacuum,actualSectorsWord_vacuum] at h
      exact congrArg Subtype.val h
    have h2:S.move y (actualSectorsWordAct F l η:H)=(actualSectorsWordAct F q η:H):=by
      have h:=hq η
      rw [heta] at h
      exact congrArg Subtype.val h
    rw [h1,actualCommonGraphWord_ground F hDense X hX η hη q,
      actualCommonGraphWord_ground F hDense X hX η hη l,h2]
  apply ContinuousLinearMap.ext
  intro v
  have hEq : (fun v:H=>X (S.move y v)) = fun v:H=>S.move y (X v):=by
    apply Continuous.ext_on hDense (X.continuous.comp (S.move y).continuous)
      ((S.move y).continuous.comp X.continuous)
    rintro _ ⟨w,hw',rfl⟩
    change X (S.move y (w:H))=S.move y (X (w:H))
    induction hw' using Submodule.span_induction with
    | mem x hx=>obtain ⟨l,rfl⟩:=hx; exact hw l
    | zero=>simp
    | add a b _ _ ha hb=>simp [Submodule.coe_add,map_add,ha,hb]
    | smul c a _ ha=>simp [Submodule.coe_smul,map_smul,ha]
  exact congrFun hEq v

include hDense hGround hAtom in
theorem actualCommonGraph_U (X:H→L[ℂ]H)
    (hX:GraphComm S.resolution.dense (F.fields univ) X)
    (x:FourMomentum):Commute X (S.U x):=by
  have h:=actualCommonGraph_move F hDense hGround hAtom X hX (jointVector x)
  change Commute X (S.U (splitPosition (jointVector x))) at h
  rwa [actualJointMeasure_splitVector] at h

#print axioms XuGap.actualCommonGraph_move
#print axioms XuGap.actualCommonGraph_U
end XuGap
