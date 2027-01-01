import ActualOldCompactGivenMinSameRaw432

/-! Original actualFramePairMatrix = preliminary(s) * member
pair word * inverse preliminary(t), based at the true root.
Dressed physical member frames and original root coordinates
are distinguished. Actual J-fold members may cross cells. -/
namespace XuGap.ActualFrameRowMinimizer851
open ActualFiniteSU2OverlapU01
noncomputable section

theorem actualOldBasedPairGauge432(r s t P Q W:SU2):
    (r*P*s⁻¹)*(s*W*t⁻¹)*(r*Q*t⁻¹)⁻¹=
      r*(P*W*Q⁻¹)*r⁻¹:=by
  group

theorem actualOldRootedPreliminaryGauge432(r s hr hs P:SU2):
    (r*hr*r⁻¹)⁻¹*(r*hs*r⁻¹)*(r*P*s⁻¹)=
      r*(hr⁻¹*hs*P)*s⁻¹:=by
  group

theorem actualOldFullProtectedConnectorGauge432(r s t u left middle right:SU2):
    (r*left*s⁻¹)*(s*middle*t⁻¹)*(u*right*t⁻¹)⁻¹=
      r*(left*middle*right⁻¹)*u⁻¹:=by
  group

variable {I J:Type}[Fintype I][DecidableEq I][Fintype J]
theorem actualOldBasedFrameGaugeMinimum432(r:SU2)(g:I→SU2)(P:I→SU2)
    (W:I→I→J→SU2)(w:J→ℝ)(h:I→SU2)
    (hm:∀f,totalCost (fun i j o=>P i*W i j o*(P j)⁻¹) w h≤
      totalCost (fun i j o=>P i*W i j o*(P j)⁻¹) w f):
    ∀f,totalCost (fun i j o=>(r*P i*(g i)⁻¹)*(g i*W i j o*(g j)⁻¹)*
      (r*P j*(g j)⁻¹)⁻¹) w (fun i=>r*h i*r⁻¹)≤
      totalCost (fun i j o=>(r*P i*(g i)⁻¹)*(g i*W i j o*(g j)⁻¹)*
      (r*P j*(g j)⁻¹)⁻¹) w f:=by
  have he:(fun i j o=>(r*P i*(g i)⁻¹)*(g i*W i j o*(g j)⁻¹)*(r*P j*(g j)⁻¹)⁻¹)=
      actualOldPairGauge432 (fun _=>r) (fun i j o=>P i*W i j o*(P j)⁻¹):=by
    funext i j o
    exact actualOldBasedPairGauge432 r (g i) (g j) (P i) (P j) (W i j o)
  rw [he]
  exact actualOldTotalCostGaugeMinimum432 (fun _=>r) r _ w h hm

end
end XuGap.ActualFrameRowMinimizer851
#print axioms XuGap.ActualFrameRowMinimizer851.actualOldBasedFrameGaugeMinimum432
#print axioms XuGap.ActualFrameRowMinimizer851.actualOldFullProtectedConnectorGauge432
