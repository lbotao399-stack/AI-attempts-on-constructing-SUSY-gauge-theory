import XuGap.ActualCommonGraphColumn
import XuGap.ActualCommonLorentzPointCentral
noncomputable section
open Set
namespace XuGap
variable {H ι L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
  (X:H→L[ℂ]H)
  (hX:GraphComm S.resolution.dense (F.fields univ) X)
  (R:LorentzAction S L) (a:L)
  (mix:ι→ι→₀ℂ)
  (hPoint:∀ i x u v,(F.form i).read x u v=
    (mix i).sum (fun j c=> c*(F.form j).read (R.position a x)
      (R.transform a u) (R.transform a v)))
  (hd:|LinearMap.det (R.position a).toLinearMap|=1)
  (hFix:∀ v:H,S.cut 0 v=v→(R.motion a).W v=v)

include hDense hGround hTrans hX hPoint hd hFix in
theorem actualCommonGraph_lorentzColumn (l:List (ActualGroundAtom F)):
    X ((R.motion a).W (actualGroundAtomColumn l F.vacuum))=
      (R.motion a).W (X (actualGroundAtomColumn l F.vacuum)):=by
  obtain ⟨q,hq⟩:=actualCommonLorentz_column R a
    (actualCommonLorentz_atom R a mix hPoint (actualLorentz_measurePreserving _ hd)) hFix l
  have h0:=actualCommonGraph_groundImage hDense hGround hTrans X hX
  rw [hq _ hGround,actualCommonGraph_eval hDense hGround hTrans X hX,
    actualCommonGraph_atomColumn hDense hGround hTrans X hX,hq _ h0]

include hDense hGround hTrans hX hPoint hd hFix in
theorem actualCommonGraph_lorentzFull (v:H):
    X ((R.motion a).W v)=(R.motion a).W (X v):=by
  have hEq:(fun v:H=>X ((R.motion a).W v))=fun v:H=>(R.motion a).W (X v):=by
    apply Continuous.ext_on (actualGroundEval_dense F hDense hGround)
      (X.continuous.comp (R.motion a).W.continuous)
      ((R.motion a).W.continuous.comp X.continuous)
    rintro _ ⟨c,rfl⟩
    change X ((R.motion a).W (actualGroundEval (F:=F) (F.vacuum:H) c))=
      (R.motion a).W (X (actualGroundEval (F:=F) (F.vacuum:H) c))
    rw [actualGroundEval,Finsupp.linearCombination_apply]
    simp only [Finsupp.sum,map_sum,map_smul]
    apply Finset.sum_congr rfl
    intro l _
    rw [actualCommonGraph_lorentzColumn hDense hGround hTrans X hX R a mix hPoint hd hFix l]
  exact congrFun hEq v

#print axioms XuGap.actualCommonGraph_lorentzColumn
#print axioms XuGap.actualCommonGraph_lorentzFull
end XuGap
