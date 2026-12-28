import XuGap.ActualTimeMollifiedPhysical
import XuGap.ActualUniformSeminorm
noncomputable section
open Set Metric
open scoped SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι) (i:ι) (f:TimeTest)
 (y:Spatial) {r:ℝ} (hf:Function.support ⇑f⊆closedBall (0:ℝ) r)
theorem actualTimeMollified_uniform :
    ActualUniformSeminormRegular S (fun n:ℕ=>(X.fields.smear i (actualTimeMollifiedProfile n f hf y)).act):=by
  intro p
  obtain ⟨C,m,hC,h,_⟩:=actualPointTimeSpatial_rows X i f y p
  refine ⟨m+2,2*C,by positivity,fun n v=>?_⟩
  change S.resolution.pieces.p p ((X.fields.smear i (actualTimeMollifiedProfile n f hf y)).act v)≤_
  rw [←actualPointTimeSpatial_eq_smear X i f y hf n]
  exact actualBlockMap_uniform_pBound S.resolution _ (actualPointTimeSpatial_left X i f y n)
    (actualBlockSeqRows _ _ (actualPointTimeSpatial_rows X i f y) n) p C m hC (h n) v
#print axioms XuGap.actualTimeMollified_uniform
end XuGap
