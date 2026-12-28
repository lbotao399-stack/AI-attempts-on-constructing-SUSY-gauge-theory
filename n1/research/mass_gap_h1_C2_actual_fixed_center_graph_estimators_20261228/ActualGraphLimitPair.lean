import XuGap.ActualGraphLimitCenter
import XuGap.ActualPairWardRemote
noncomputable section
open Filter Topology
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 {D F:ℕ→Module.End ℂ S.resolution.smooth} {A B:Module.End ℂ S.resolution.smooth}
 (hD:ActualGraphConverges S D A) (hF:ActualGraphConverges S F B)
 (hU:ActualUniformSeminormRegular S D) (hV:ActualUniformSeminormRegular S F)
omit [CompleteSpace H] in
include hD hF hU hV in
theorem actualGraph_spatialPair (x y:Spatial):
    ActualGraphConverges S (fun n=>actualSpatialPair (S:=S) (D n) (F n) x y)
      (actualSpatialPair (S:=S) A B x y):=by
  unfold actualSpatialPair actualSpatialOdd
  exact ActualGraphConverges.add S
    (ActualGraphConverges.mul S (ActualGraphConverges.shift S hF (spaceVector x))
      (ActualGraphConverges.shift S hD (spaceVector y)) (ActualUniformSeminormRegular.shift S hV _))
    (ActualGraphConverges.mul S (ActualGraphConverges.shift S hD (spaceVector y))
      (ActualGraphConverges.shift S hF (spaceVector x)) (ActualUniformSeminormRegular.shift S hU _))
omit [CompleteSpace H] in
include hU hV in
theorem actualUniform_spatialPair (x y:Spatial):
    ActualUniformSeminormRegular S (fun n=>actualSpatialPair (S:=S) (D n) (F n) x y):=by
  unfold actualSpatialPair actualSpatialOdd
  exact ActualUniformSeminormRegular.add S
    (ActualUniformSeminormRegular.mul S (ActualUniformSeminormRegular.shift S hV _) (ActualUniformSeminormRegular.shift S hU _))
    (ActualUniformSeminormRegular.mul S (ActualUniformSeminormRegular.shift S hU _) (ActualUniformSeminormRegular.shift S hV _))
include hD hF hU hV in
theorem actualGraph_centeredPair (d:Spatial) (b:Bool):
    ActualGraphConverges S (fun n=>actualCenteredPairComponent X (D n) (F n) d b)
      (actualCenteredPairComponent X A B d b):=by
  cases b
  · unfold actualCenteredPairComponent actualPairReal actualSpatialPairStar
    simp only [Bool.false_eq_true,if_false]
    exact ActualGraphConverges.centered S X (ActualGraphConverges.smul S
        (ActualGraphConverges.add S (actualGraph_spatialPair hD hF hU hV 0 d) (actualGraph_spatialPair hD hF hU hV d 0)) _)
  · unfold actualCenteredPairComponent actualPairImag actualSpatialPairStar
    simp only [if_true]
    exact ActualGraphConverges.centered S X (ActualGraphConverges.smul S
        (ActualGraphConverges.sub S (actualGraph_spatialPair hD hF hU hV 0 d) (actualGraph_spatialPair hD hF hU hV d 0)) _)
include hU hV in
theorem actualUniform_centeredPair (d:Spatial) (b:Bool):
    ActualUniformSeminormRegular S (fun n=>actualCenteredPairComponent X (D n) (F n) d b):=by
  cases b
  · unfold actualCenteredPairComponent actualPairReal actualSpatialPairStar
    simp only [Bool.false_eq_true,if_false]
    exact actualUniformSeminorm_center X (ActualUniformSeminormRegular.smul S
        (ActualUniformSeminormRegular.add S (actualUniform_spatialPair hU hV 0 d) (actualUniform_spatialPair hU hV d 0)) _)
  · unfold actualCenteredPairComponent actualPairImag actualSpatialPairStar
    simp only [if_true]
    exact actualUniformSeminorm_center X (ActualUniformSeminormRegular.smul S
        (ActualUniformSeminormRegular.sub S (actualUniform_spatialPair hU hV 0 d) (actualUniform_spatialPair hU hV d 0)) _)
#print axioms XuGap.actualGraph_spatialPair
#print axioms XuGap.actualUniform_spatialPair
#print axioms XuGap.actualGraph_centeredPair
#print axioms XuGap.actualUniform_centeredPair
end XuGap
