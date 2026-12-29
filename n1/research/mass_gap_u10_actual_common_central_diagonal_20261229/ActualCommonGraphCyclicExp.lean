import XuGap.ActualGroundCornerExpSupported
noncomputable section
open Set
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}

def actualCommonGraphLinear (F:ContinuumFields S.resolution ι):Submodule ℂ (H→L[ℂ]H) where
  carrier:={X|GraphComm S.resolution.dense (F.fields univ) X}
  zero_mem' := by
    have h:=actualCommonGraph_smul (F:=F) 0 1 actualCommonGraph_one
    simpa using h
  add_mem' := fun hx hy=>actualCommonGraph_add _ _ hx hy
  smul_mem' c x hx:=actualCommonGraph_smul c x hx

def actualCommonGraphVacuum (F:ContinuumFields S.resolution ι):Submodule ℂ H:=
  (actualCommonGraphLinear F).map (actualGroundCornerEval (F.vacuum:H))

variable (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))

include hDense hGround hTrans in
theorem actualCommonGraphVacuum_exp (A:H→L[ℂ]H) (t:ℝ)
    (hA:IsSelfAdjoint A) (hAE:Commute A (S.cut 0))
    (hAC:∀ l:List (ActualGroundAtom F),Commute A (actualGroundAtomCorner l)):
    actualGroundExp A t F.vacuum∈actualCommonGraphVacuum F:=by
  let Z:=actualGroundExpSupported (S:=S) A t
  have h:=actualGroundExpSupported_props (F:=F) A t hA hAE hAC
  dsimp only at h
  obtain ⟨hZ,hZ',hZE,hZE',hComm,hComm'⟩:=h
  let T:=actualGroundUnitaryExtend Z hZ hComm hDense hGround
  refine ⟨T,actualGroundUnitaryExtend_graph Z hZ hComm hDense hGround hZE hTrans hZ' hComm' hZE',?_⟩
  change T F.vacuum=actualGroundExp A t F.vacuum
  rw [actualGroundUnitaryExtend_vacuum Z hZ hComm hDense hGround hZE]
  change actualGroundExp A t (S.cut 0 F.vacuum)=actualGroundExp A t F.vacuum
  rw [hGround]

theorem actualCommonGraphVacuum_one:
    (F.vacuum:H)∈actualCommonGraphVacuum F:=by
  exact ⟨1,actualCommonGraph_one,rfl⟩

#print axioms XuGap.actualCommonGraphVacuum_exp
#print axioms XuGap.actualCommonGraphVacuum_one
end XuGap
