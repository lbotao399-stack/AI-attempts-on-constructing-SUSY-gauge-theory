import XuGap.ActualCommonLorentzCentral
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
  (Z:H→L[ℂ]H)
  (hZ:ContinuousLinearMap.adjoint Z*Z=S.cut 0)
  (hComm:∀ l:List (ActualGroundAtom F),Commute Z (actualGroundAtomCorner l))
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hZE:S.cut 0 * Z=Z)

include hAtom hFix hZE in
theorem actualCommonLorentz_extension (v:H):
    actualGroundUnitaryExtend Z hZ hComm hDense hGround ((R.motion a).W v)=
    (R.motion a).W (actualGroundUnitaryExtend Z hZ hComm hDense hGround v):=by
  let T:=actualGroundUnitaryExtend Z hZ hComm hDense hGround
  have hEq:(fun v:H=>T ((R.motion a).W v))=fun v:H=>(R.motion a).W (T v):=by
    apply Continuous.ext_on (actualGroundEval_dense F hDense hGround)
      (T.continuous.comp (R.motion a).W.continuous)
      ((R.motion a).W.continuous.comp T.continuous)
    rintro _ ⟨c,rfl⟩
    change T ((R.motion a).W (actualGroundEval (F:=F) (F.vacuum:H) c))=
      (R.motion a).W (T (actualGroundEval (F:=F) (F.vacuum:H) c))
    rw [actualGroundEval,Finsupp.linearCombination_apply]
    simp only [Finsupp.sum,map_sum,map_smul]
    apply Finset.sum_congr rfl
    intro l _
    rw [actualCommonLorentz_extension_column R a hAtom hFix Z hZ hComm hDense hGround hZE l]
  exact congrFun hEq v

#print axioms XuGap.actualCommonLorentz_extension
end XuGap
