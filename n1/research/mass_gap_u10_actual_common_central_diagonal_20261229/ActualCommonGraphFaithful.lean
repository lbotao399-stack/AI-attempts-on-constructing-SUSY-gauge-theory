import XuGap.ActualCommonGraphCorner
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
/-- The original common vacuum is separating for the full actual graph
commutant, without choosing a pure ground fiber. -/
theorem actualCommonGraph_faithful
    (X Y:H→L[ℂ]H)
    (hX:GraphComm S.resolution.dense (F.fields univ) X)
    (hY:GraphComm S.resolution.dense (F.fields univ) Y)
    (hEq:X F.vacuum=Y F.vacuum):X=Y:=by
  let η:S.resolution.smooth:=(S.input 0).includeBand (X F.vacuum)
  have hx:(η:H)=X F.vacuum:=actualSectorsComm_ground F hDense hGround hAtom X hX
  have hy:(η:H)=Y F.vacuum:=hx.trans hEq
  have hw(l:List (F.fields univ)):X (F.word l:H)=Y (F.word l:H):=by
    rw [actualCommonGraphWord_ground F hDense X hX η hx,actualCommonGraphWord_ground F hDense Y hY η hy]
  apply ContinuousLinearMap.ext
  intro v
  have he : (fun v:H=>X v)=(fun v:H=>Y v):=by
    apply Continuous.ext_on hDense X.continuous Y.continuous
    rintro _ ⟨w,hW,rfl⟩
    change X (w:H)=Y (w:H)
    induction hW using Submodule.span_induction with
    | mem x hx=>obtain ⟨l,rfl⟩:=hx; exact hw l
    | zero=>simp
    | add a b _ _ ha hb=>simp [Submodule.coe_add,map_add,ha,hb]
    | smul c a _ ha=>simp [Submodule.coe_smul,map_smul,ha]
  exact congrFun he v

include hDense hGround hAtom in
theorem actualCommonGraph_corner_faithful
    (X Y:H→L[ℂ]H)
    (hX:GraphComm S.resolution.dense (F.fields univ) X)
    (hY:GraphComm S.resolution.dense (F.fields univ) Y)
    (hEq:X*S.cut 0=Y*S.cut 0):X=Y:=by
  apply actualCommonGraph_faithful F hDense hGround hAtom X Y hX hY
  have h:=congrArg (fun T:H→L[ℂ]H=>T F.vacuum) hEq
  simpa only [ContinuousLinearMap.mul_apply,hGround] using h

#print axioms XuGap.actualCommonGraph_faithful
#print axioms XuGap.actualCommonGraph_corner_faithful
end XuGap
