import XuGap.ActualDiagonalPointGraphTest
import XuGap.ActualDiagonalCompactEquality
import XuGap.ActualPresectorPointCovariance
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)

theorem actualDiagonalPoint_graphDetect (X:H→L[ℂ]H)
    (hX:GraphComm S.resolution.dense (F.fields univ) X)
    (u0 v0 u1 v1:S.resolution.smooth)
    (hu:(u1:H)=ContinuousLinearMap.adjoint X (u0:H))
    (hv:(v1:H)=X (v0:H))
    (i:ι) (x:Momentum):
    (F.form i).read x u1 v0=(F.form i).read x u0 v1:=by
  exact actualDiagonalCompact_equal (fun y=>(F.form i).read y u1 v0)
    (fun y=>(F.form i).read y u0 v1) ((F.form i).continuous u1 v0)
      ((F.form i).continuous u0 v1)
      (fun f hf=>actualDiagonalPoint_graphTest F X hX u0 v0 u1 v1 hu hv i f hf)
      (fun f hf=>⟨(f.continuous.mul ((F.form i).continuous u1 v0)).integrable_of_hasCompactSupport hf.mul_right,
        (f.continuous.mul ((F.form i).continuous u0 v1)).integrable_of_hasCompactSupport hf.mul_right⟩) x

#print axioms XuGap.actualDiagonalPoint_graphDetect
end XuGap
