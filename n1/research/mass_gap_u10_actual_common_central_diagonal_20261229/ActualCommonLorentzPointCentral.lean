import XuGap.ActualCommonLorentzMeasure
noncomputable section
open Set
namespace XuGap
variable {H ι L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (R:LorentzAction S L) (a:L)
  (mix:ι→ι→₀ℂ)
  (hPoint:∀ i x u v,(F.form i).read x u v=
    (mix i).sum (fun j c=> c*(F.form j).read (R.position a x)
      (R.transform a u) (R.transform a v)))
  (hd:|LinearMap.det (R.position a).toLinearMap|=1)
  (hFix:∀ v:H,S.cut 0 v=v→(R.motion a).W v=v)
  (Z:H→L[ℂ]H)
  (hZ:ContinuousLinearMap.adjoint Z*Z=S.cut 0)
  (hComm:∀ l:List (ActualGroundAtom F),Commute Z (actualGroundAtomCorner l))
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hZE:S.cut 0 * Z=Z)

include hPoint hd hFix hZE in
theorem actualCommonLorentz_pointCentral (v:H):
    actualGroundUnitaryExtend Z hZ hComm hDense hGround ((R.motion a).W v)=
    (R.motion a).W (actualGroundUnitaryExtend Z hZ hComm hDense hGround v):=
  actualCommonLorentz_extension R a
    (actualCommonLorentz_atom R a mix hPoint (actualLorentz_measurePreserving _ hd))
    hFix Z hZ hComm hDense hGround hZE v

#print axioms XuGap.actualCommonLorentz_pointCentral
end XuGap
