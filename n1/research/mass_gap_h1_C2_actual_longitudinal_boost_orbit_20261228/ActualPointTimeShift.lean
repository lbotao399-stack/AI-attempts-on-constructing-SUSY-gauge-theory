import XuGap.ActualTimeMollifiedPhysical
import XuGap.ActualSeminormStrongProduct
noncomputable section
open Filter Topology Set Metric
open scoped SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (i:ι) (f:TimeTest) {r:ℝ} (hf:Function.support ⇑f⊆closedBall (0:ℝ) r)
include hf in
theorem actualPointTime_spatialShift (y:Spatial):
    (actualPointTimeMap (X.fields.form i) f y).linear S.resolution=
      S.shiftCore (spaceVector y) ((actualPointTimeMap (X.fields.form i) f 0).linear S.resolution):=by
  let D (n:ℕ):=(X.fields.smear i (actualTimeMollifiedProfile n f hf 0)).act
  let A:=(actualPointTimeMap (X.fields.form i) f 0).linear S.resolution
  let F (n:ℕ):=(X.fields.smear i (actualTimeMollifiedProfile n f hf y)).act
  let B:=(actualPointTimeMap (X.fields.form i) f y).linear S.resolution
  have hd:ActualSeminormStrongLimit S D A:=actualTimeMollifiedPhysical_p_limit X i f 0 hf
  have hf':ActualSeminormStrongLimit S F B:=actualTimeMollifiedPhysical_p_limit X i f y hf
  have hprof (n:ℕ):actualTimeMollifiedProfile n f hf y=
      actualTestShift (spaceVector y) (actualTimeMollifiedProfile n f hf 0):=by
    unfold actualTimeMollifiedProfile
    rw [actualTestShift_add,map_zero,add_zero]
  have hshift (n:ℕ):F n=S.shiftCore (spaceVector y) (D n):=by
    unfold F D
    rw [hprof,actualContinuumSmear_shift X i _ (actualTimeMollifiedProfile_compact n f hf 0) _]
  change B=S.shiftCore _ A
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply tendsto_nhds_unique (hf'.hilbert S v)
  have ht:=((S.move (spaceVector y)).continuous.tendsto _).comp (hd.hilbert S (S.translate (-(spaceVector y)) v))
  refine ht.congr ?_
  intro n
  change (S.shiftCore (spaceVector y) (D n) v:H)=(F n v:H)
  rw [hshift]
#print axioms XuGap.actualPointTime_spatialShift
end XuGap
