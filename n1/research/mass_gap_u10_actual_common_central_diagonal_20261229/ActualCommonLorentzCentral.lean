import XuGap.ActualCommonLorentzWord
noncomputable section
open Set
namespace XuGap
variable {H ι L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (R:LorentzAction S L)
  (a:L)
  (hAtom : ∀ A:ActualGroundAtom F,∃ q:List (ActualGroundAtom F)→₀ℂ,
    ∀ v:S.resolution.smooth,
    R.transform a (A.field.val.act v)=
      q.sum (fun l c=>c•actualGroundAtomAct l (R.transform a v)))
  (hFix:∀ v:H,S.cut 0 v=v→(R.motion a).W v=v)

include hAtom hFix in
theorem actualCommonLorentz_column (l:List (ActualGroundAtom F)):
    ∃ q:List (ActualGroundAtom F)→₀ℂ,
      ∀ v:H, S.cut 0 v=v →
        (R.motion a).W (actualGroundAtomColumn l v)=actualGroundEval (F:=F) v q:=by
  obtain ⟨q,hq⟩:=actualCommonLorentz_word R a hAtom l
  refine ⟨q,?_⟩
  intro v hv
  let η: S.resolution.smooth:=(S.input 0).includeBand v
  have hη:S.cut 0 (η:H)=(η:H):=by
    change S.cut 0 (S.cut 0 v)=S.cut 0 v
    simp only [hv]
  have hηfix:R.transform a η=η:=Subtype.ext (hFix η hη)
  have h:=hq η
  rw [hηfix] at h
  have h' := congrArg Subtype.val h
  change (R.motion a).W (actualGroundAtomAct l η:H)=_ at h'
  rw [actualGroundAtomColumn_apply,actualGroundEval,Finsupp.linearCombination_apply]
  convert h' using 1
  simp only [Finsupp.sum,Submodule.coe_sum,Submodule.coe_smul]
  rfl

variable (Z:H→L[ℂ]H)
  (hZ:ContinuousLinearMap.adjoint Z*Z=S.cut 0)
  (hComm:∀ l:List (ActualGroundAtom F),Commute Z (actualGroundAtomCorner l))
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hZE:S.cut 0 * Z=Z)

include hAtom hFix hZE in
theorem actualCommonLorentz_extension_column (l:List (ActualGroundAtom F)):
    actualGroundUnitaryExtend Z hZ hComm hDense hGround
      ((R.motion a).W (actualGroundAtomColumn l F.vacuum))=
    (R.motion a).W (actualGroundUnitaryExtend Z hZ hComm hDense hGround
      (actualGroundAtomColumn l F.vacuum)):=by
  obtain ⟨q,hq⟩:=actualCommonLorentz_column R a hAtom hFix l
  have h0:S.cut 0 (Z F.vacuum)=Z F.vacuum:=congrArg (fun A:H→L[ℂ]H=>A F.vacuum) hZE
  rw [hq _ hGround,actualGroundUnitaryExtend_eval,actualGroundUnitaryExtend_column,hq _ h0]

#print axioms XuGap.actualCommonLorentz_column
#print axioms XuGap.actualCommonLorentz_extension_column
end XuGap
