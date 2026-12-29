import XuGap.ActualDiagonalPointGraphDetect
import XuGap.RealCutoff
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)

/-- Literal graph commutation and spectral cut commutation imply
the true original point corner commutes, by compact test detection.
No a priori point operator disintegration is used. -/
theorem actualDiagonalPoint_graphComm (X:H→L[ℂ]H)
    (hX:GraphComm S.resolution.dense (F.fields univ) X)
    (e:ℝ) (hCut:Commute X (S.cut e))
    (hCutAdj:Commute (ContinuousLinearMap.adjoint X) (S.cut e))
    (i:ι) (x:Momentum):Commute X (physicalPoint (F.form i) e x):=by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  let u0:= (S.input e).includeBand u
  let v0:= (S.input e).includeBand v
  let u1:= (S.input e).includeBand (ContinuousLinearMap.adjoint X u)
  let v1:= (S.input e).includeBand (X v)
  have hu1:(u1:H)=ContinuousLinearMap.adjoint X (u0:H):=by
    change S.cut e (ContinuousLinearMap.adjoint X u)=ContinuousLinearMap.adjoint X (S.cut e u)
    exact congrArg (fun D:H→L[ℂ]H=>D u) hCutAdj.eq.symm
  have hv1:(v1:H)=X (v0:H):=by
    change S.cut e (X v)=X (S.cut e v)
    exact congrArg (fun D:H→L[ℂ]H=>D v) hCut.eq.symm
  change ⟪u,X (physicalPoint (F.form i) e x v)⟫_ℂ=
    ⟪u,physicalPoint (F.form i) e x (X v)⟫_ℂ
  rw [←ContinuousLinearMap.adjoint_inner_left,physicalPoint_element,physicalPoint_element]
  change (F.form i).read x u1 v0 = (F.form i).read x u0 v1
  exact actualDiagonalPoint_graphDetect F X hX u0 v0 u1 v1 hu1 hv1 i x

#print axioms XuGap.actualDiagonalPoint_graphComm
end XuGap
