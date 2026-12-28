import XuGap.ActualPointTimeUniform
import XuGap.ActualRapidBlockConvergence
import XuGap.SpatialError
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (i:ι) (f:TimeTest) (y:Spatial)
def actualSpatialMollifier (n:ℕ):ContDiffBump (0:Spatial):=
  ⟨1/(2*((n:ℝ)+1)),1/((n:ℝ)+1),by positivity,by
    apply (div_lt_div_iff_of_pos_left (by norm_num) (by positivity) (by positivity)).mpr
    linarith [Nat.cast_nonneg (α:=ℝ) n]⟩
theorem actualSpatialMollifier_radius :Tendsto (fun n:ℕ=>(actualSpatialMollifier n).rOut) atTop (𝓝 0):=by
  simpa [actualSpatialMollifier] using tendsto_one_div_add_atTop_nhds_zero_nat
def actualPointTimeSpatialBlock (n j k:ℕ):H→L[ℂ] H:=
  ∫ z,(actualSpatialMollifier n).normed volume z • actualPointTimeBlock (X.fields.form i) f (y+z) j k
theorem actualPointTimeSpatial_integrable (n j k:ℕ):
    Integrable (fun z:Spatial=>(actualSpatialMollifier n).normed volume z •
      actualPointTimeBlock (X.fields.form i) f (y+z) j k):=by
  have hcont:Continuous (fun z:Spatial=>actualPointTimeBlock (X.fields.form i) f (y+z) j k):=
    (actualPointTime_block_cont X i f j k).comp (continuous_const.add continuous_id)
  exact ((actualSpatialMollifier n).continuous_normed.smul hcont).integrable_of_hasCompactSupport
    (actualSpatialMollifier n).hasCompactSupport_normed.smul_right
theorem actualPointTimeSpatial_left (n j k:ℕ):
    S.resolution.band j*actualPointTimeSpatialBlock X i f y n j k=actualPointTimeSpatialBlock X i f y n j k:=by
  let T:(H→L[ℂ] H)→L[ℝ](H→L[ℂ] H):=(ContinuousLinearMap.mul ℂ _ (S.resolution.band j)).restrictScalars ℝ
  change T (∫ z,(actualSpatialMollifier n).normed volume z • actualPointTimeBlock (X.fields.form i) f (y+z) j k)=_
  rw [←T.integral_comp_comm (actualPointTimeSpatial_integrable X i f y n j k)]
  apply integral_congr_ae
  filter_upwards with z
  rw [map_smul]
  congr 1
  exact actualPointTime_block_left (X.fields.form i) f (y+z) j k
theorem actualPointTimeSpatial_rows (p:ℕ):
    ∃ C:ℝ,∃ m:ℕ,0≤C∧
      (∀ n j k:ℕ,(1+(j:ℝ))^p*‖actualPointTimeSpatialBlock X i f y n j k‖≤C*(1+(k:ℝ))^m)∧
      (∀ j k:ℕ,(1+(j:ℝ))^p*‖actualPointTimeBlock (X.fields.form i) f y j k‖≤C*(1+(k:ℝ))^m):=by
  obtain ⟨C,m,hC,h⟩:=actualPointTime_block_uniform_rows X i f p
  refine ⟨C,m,hC,fun n j k=>?_,h y⟩
  rw [←le_div_iff₀' (by positivity :0<(1+(j:ℝ))^p)]
  unfold actualPointTimeSpatialBlock
  apply bump_norm
  intro z hz
  exact (le_div_iff₀' (by positivity)).mpr (h (y+z) j k)
theorem actualPointTimeSpatial_limit (j k:ℕ):
    Tendsto (fun n=>actualPointTimeSpatialBlock X i f y n j k) atTop
      (𝓝 (actualPointTimeBlock (X.fields.form i) f y j k)):=by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont:= (actualPointTime_block_cont X i f j k).continuousAt (x:=y)
  obtain ⟨d,hd,hclose⟩:=Metric.continuousAt_iff.mp hcont (ε/2) (half_pos hε)
  filter_upwards [actualSpatialMollifier_radius.eventually (gt_mem_nhds hd)] with n hn
  let B:=actualPointTimeBlock (X.fields.form i) f y j k
  let b:=actualSpatialMollifier n
  have he:actualPointTimeSpatialBlock X i f y n j k-B=
      ∫ z,b.normed volume z • (actualPointTimeBlock (X.fields.form i) f (y+z) j k-B):=by
    simp_rw [smul_sub]
    rw [integral_sub (actualPointTimeSpatial_integrable X i f y n j k)
      (b.integrable_normed.smul_const _),b.integral_normed_smul]
    rfl
  rw [dist_eq_norm,he]
  refine (bump_norm b (K:=ε/2) (fun z hz=>?_)).trans_lt (by linarith)
  have hz':dist (y+z) y<d:=by
    rw [dist_eq_norm,show y+z-y=z by abel]
    exact hz.trans_lt hn
  exact (hclose hz').le
def actualPointTimeSpatialMap (n:ℕ):ActualRapidBandMap S.resolution:=
  actualBlockSeqMap S.resolution (actualPointTimeBlock (X.fields.form i) f y)
    (actualPointTimeSpatialBlock X i f y) (actualPointTimeSpatial_left X i f y)
    (actualPointTimeSpatial_rows X i f y) n
theorem actualPointTimeSpatial_p_limit (p:ℕ) (v:S.resolution.smooth):
    Tendsto (fun n=>S.resolution.pieces.p p (((actualPointTimeSpatialMap X i f y n).linear S.resolution v)-
      (actualPointTimeMap (X.fields.form i) f y).linear S.resolution v)) atTop (𝓝 0):=
  actualBlockSeq_p_limit S.resolution _ (actualPointTime_block_left (X.fields.form i) f y)
    (actualPointTime_block_rows (X.fields.form i) f y) _
    (actualPointTimeSpatial_left X i f y) (actualPointTimeSpatial_rows X i f y)
    (actualPointTimeSpatial_limit X i f y) p v
#print axioms XuGap.actualSpatialMollifier_radius
#print axioms XuGap.actualPointTimeSpatial_integrable
#print axioms XuGap.actualPointTimeSpatial_left
#print axioms XuGap.actualPointTimeSpatial_rows
#print axioms XuGap.actualPointTimeSpatial_limit
#print axioms XuGap.actualPointTimeSpatial_p_limit
end XuGap
