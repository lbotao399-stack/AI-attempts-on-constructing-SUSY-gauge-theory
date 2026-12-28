import XuGap.ActualUnitTimeMap
import XuGap.ActualTimeMollifiedSupportSharp
import XuGap.ActualTimeMollifiedUniform
import XuGap.ActualGraphLimitLocal
import XuGap.ApartRegions
import XuGap.TimeWord
noncomputable section
open Filter Topology Set Metric Real
open scoped SchwartzMap InnerProductSpace
namespace XuGap
theorem actualUnitTimeProfile_support (f:TimeTest) {R:ℝ}
    (hf:Function.support ⇑f⊆closedBall (0:ℝ) R):
    Function.support ⇑(timeDilate f 2)⊆closedBall (0:ℝ) (R/2):=by
  intro t ht
  have h:timeDilate f 2 t≠0:=ht
  rw [timeDilate_apply _ (by norm_num:0<(2:ℝ))] at h
  have h0:f (2*t)≠0:=fun hz=>h (by simp [hz])
  have hm:=hf h0
  rw [mem_closedBall,Real.dist_eq,sub_zero,abs_mul,abs_of_pos (by norm_num:0<(2:ℝ))] at hm
  rw [mem_closedBall,Real.dist_eq,sub_zero]
  linarith
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (i j:ι) (y z:Spatial) (f g:TimeTest) {R:ℝ}
 (hf:Function.support ⇑f⊆closedBall (0:ℝ) R)
 (hg:Function.support ⇑g⊆closedBall (0:ℝ) R)
 (hsep:6*R<‖y-z‖)
include hf hg hsep in
theorem actualOriginalUnitTime_local:
    actualUnitTimeMap (X.fields.form i) y f*actualUnitTimeMap (X.fields.form j) z g=
      gradePhase (X.fields.parity i) (X.fields.parity j) •
      (actualUnitTimeMap (X.fields.form j) z g*actualUnitTimeMap (X.fields.form i) y f):=by
  let a:=timeDilate f 2
  let b:=timeDilate g 2
  let ha:=actualUnitTimeProfile_support f hf
  let hb:=actualUnitTimeProfile_support g hg
  let U (n:ℕ):= (X.fields.smear i (actualTimeMollifiedProfile n a ha y)).act
  let V (n:ℕ):= (X.fields.smear j (actualTimeMollifiedProfile n b hb z)).act
  have hU:ActualGraphConverges S U (actualUnitTimeMap (X.fields.form i) y f):=
    actualTimeMollifiedPhysical_p_limit X i a y ha
  have hV:ActualGraphConverges S V (actualUnitTimeMap (X.fields.form j) z g):=
    actualTimeMollifiedPhysical_p_limit X j b z hb
  have hU':ActualUniformSeminormRegular S U:=actualTimeMollified_uniform X i a y ha
  have hV':ActualUniformSeminormRegular S V:=actualTimeMollified_uniform X j b z hb
  apply ActualGraphConverges.gradedComm S hU hV hU' hV' (gradePhase (X.fields.parity i) (X.fields.parity j))
  have hgap:0<(‖y-z‖-6*R)/6:=div_pos (sub_pos.mpr hsep) (by norm_num)
  filter_upwards [actualSpatialMollifier_radius.eventually (gt_mem_nhds hgap)] with n hn
  have hap:apart (closedBall (spaceVector y) ((actualSpatialMollifier n).rOut+2*(R/2)))
      (closedBall (spaceVector z) ((actualSpatialMollifier n).rOut+2*(R/2))):=by
    apply equal_time_balls (by rfl)
    rw [←map_sub,spaceVector_norm]
    linarith
  have h:=X.fields.localPair i j _ _ (actualTimeMollifiedProfile_compact n a ha y)
    (actualTimeMollifiedProfile_compact n b hb z) (apart_mono hap
      (actualTimeMollifiedProfile_support_sharp n a ha y) (actualTimeMollifiedProfile_support_sharp n b hb z))
  unfold U V
  rw [h]
  by_cases hb:X.fields.parity i && X.fields.parity j <;> simp [gradePhase,hb,neg_one_smul ℂ]
  exact (neg_one_smul ℂ _).symm
#print axioms XuGap.actualUnitTimeProfile_support
#print axioms XuGap.actualOriginalUnitTime_local
end XuGap
