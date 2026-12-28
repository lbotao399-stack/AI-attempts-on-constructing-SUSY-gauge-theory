import XuGap.ActualLocalRowFar
noncomputable section
open Set Filter Topology Metric
open scoped InnerProductSpace
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
theorem actualSpatialPair_local (A B:Module.End ℂ S.resolution.smooth) {r:ℝ}
    (hA:A∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) true)
    (hB:B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) true)
    {x y:Spatial} (h:6*r<‖y-x‖):
    actualSpatialPair (S:=S) A B x y=0:=by
  have he (z:Spatial):translated (spaceVector z) (closedBall (0:Momentum) r)=closedBall (spaceVector z) r:=by
    ext a
    simp [translated,Metric.mem_closedBall,dist_eq_norm]
  have hb:=actualLocalRow_shift X (closedBall (0:Momentum) r) true B hB (spaceVector x)
  have ha:=actualLocalRow_shift X (closedBall (0:Momentum) r) true A hA (spaceVector y)
  rw [he] at hb ha
  have hap:apart (closedBall (spaceVector x) r) (closedBall (spaceVector y) r):=by
    apply equal_time_balls (by rfl)
    rw [←map_sub,spaceVector_norm,norm_sub_rev]
    linarith
  have hh:=actualLocalLinearRow_pair X.fields hap true true hb ha
  unfold actualSpatialPair actualSpatialOdd
  rw [hh]
  change (-1:ℂ) • _ + _ = 0
  apply LinearMap.ext
  intro v
  simp [LinearMap.add_apply,LinearMap.smul_apply,neg_smul]
#print axioms XuGap.actualSpatialPair_local
end XuGap
