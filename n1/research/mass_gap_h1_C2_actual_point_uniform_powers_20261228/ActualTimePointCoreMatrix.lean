import XuGap.ActualTimeMollifiedPhysical
import XuGap.ActualSeminormStrongProduct
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (i:ι) (f:TimeTest) (y:Spatial) {r:ℝ}
 (hf:Function.support ⇑f⊆closedBall (0:ℝ) r)
def actualTimePointCoreRead (u v:S.resolution.smooth) (z:Spatial):ℂ:=
  ∫ t:ℝ,f t*(X.fields.form i).read ((2*t) • axis 0+spaceVector z) u v
theorem actualTimePointCoreRead_cont (u v:S.resolution.smooth):
    Continuous (actualTimePointCoreRead X i f u v):=by
  apply continuous_iff_continuousAt.mpr
  intro z
  unfold actualTimePointCoreRead
  let C:=4*(X.fields.form i).C*S.resolution.pieces.p ((X.fields.form i).m+2) u*
    S.resolution.pieces.p ((X.fields.form i).m+2) v
  apply tendsto_integral_filter_of_dominated_convergence (fun t:ℝ=>‖f t‖*C)
  · exact Eventually.of_forall fun w=>(f.continuous.mul ((X.fields.form i).continuous u v |>.comp
      (by fun_prop:Continuous (fun t:ℝ=>(2*t) • axis 0+spaceVector w)))).aestronglyMeasurable
  · exact Eventually.of_forall fun w=>Eventually.of_forall fun t=>by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((X.fields.form i).bound _ u v) (norm_nonneg _)
  · exact f.integrable.norm.mul_const _
  · exact Eventually.of_forall fun t=>((X.fields.form i).continuous u v |>.comp
      ((continuous_const.add spaceVector.continuous):Continuous (fun w:Spatial=>(2*t) • axis 0+spaceVector w))).tendsto z |>.const_mul (f t)
theorem actualTimeMollified_coreMatrix (n:ℕ) (u v:S.resolution.smooth):
    ⟪(u:H),((X.fields.smear i (actualTimeMollifiedProfile n f hf y)).act v:H)⟫_ℂ=
      ∫ z:Spatial,((actualSpatialMollifier n).normed volume z:ℂ)*actualTimePointCoreRead X i f u v (y+z):=by
  let F:=X.fields.form i
  let a:=actualTimeMollifiedProfile n f hf y
  have ha:HasCompactSupport (⇑a:Momentum→ℂ):=actualTimeMollifiedProfile_compact n f hf y
  change ⟪(u:H),((X.fields.smear i a).act v:H)⟫_ℂ=_
  rw [X.fields.sample i a ha]
  let G (x:Momentum):=a x*F.read x u v
  have hG:Integrable G:=(a.continuous.mul (F.continuous u v)).integrable_of_hasCompactSupport ha.mul_right
  change (∫ x,G x)=_
  rw [←integral_add_right_eq_self G (spaceVector y)]
  rw [actualTimeSpatial_integral_spatialFirst _ (hG.comp_add_right _)]
  apply integral_congr_ae
  filter_upwards with z
  let b:ℂ:=((actualSpatialMollifier n).normed volume z:ℂ)
  let W (t:ℝ):=F.read (t • axis 0+spaceVector (y+z)) u v
  have he : (∫ t:ℝ,G (t • axis 0+spaceVector z+spaceVector y))=
      ∫ t:ℝ,(1/2:ℝ) • (b*f ((1/2:ℝ)*t)*W (2*((1/2:ℝ)*t))):=by
    apply integral_congr_ae
    filter_upwards with t
    unfold G W a b
    rw [show t • axis 0+spaceVector z+spaceVector y=t • axis 0+spaceVector (y+z) by rw [map_add];abel,
      actualTimeMollifiedProfile_value]
    rw [show 2*((1/2:ℝ)*t)=t by ring]
    simp only [Complex.real_smul]
    ring
  rw [he,time_change_scale (fun t=>b*f t*W (2*t)) (by norm_num:0<(1/2:ℝ))]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  rfl
include hf in
theorem actualTimePointCore_matrix (u v:S.resolution.smooth):
    ⟪(u:H),((actualPointTimeMap (X.fields.form i) f y).linear S.resolution v:H)⟫_ℂ=
      actualTimePointCoreRead X i f u v y:=by
  let D (n:ℕ):=(X.fields.smear i (actualTimeMollifiedProfile n f hf y)).act
  let A:=(actualPointTimeMap (X.fields.form i) f y).linear S.resolution
  have hD:ActualSeminormStrongLimit S D A:=actualTimeMollifiedPhysical_p_limit X i f y hf
  have ht:= (tendsto_const_nhds (x:=(u:H))).inner (hD.hilbert S v) (𝕜:=ℂ)
  apply tendsto_nhds_unique ht
  simp_rw [D,actualTimeMollified_coreMatrix X i f y hf]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let W:=actualTimePointCoreRead X i f u v
  have hcont:Continuous W:=actualTimePointCoreRead_cont X i f u v
  obtain ⟨d,hd,hclose⟩:=Metric.continuousAt_iff.mp (hcont.continuousAt (x:=y)) (ε/2) (half_pos hε)
  filter_upwards [actualSpatialMollifier_radius.eventually (gt_mem_nhds hd)] with n hn
  let b:=actualSpatialMollifier n
  change dist (∫ z:Spatial,(b.normed volume z:ℂ)*W (y+z)) (W y)<ε
  have hi:Integrable (fun z:Spatial=>b.normed volume z • W (y+z)):=
    (b.continuous_normed.smul (hcont.comp (continuous_const.add continuous_id))).integrable_of_hasCompactSupport
      b.hasCompactSupport_normed.smul_right
  have he:(∫ z:Spatial,(b.normed volume z:ℂ)*W (y+z))-W y=
      ∫ z:Spatial,b.normed volume z • (W (y+z)-W y):=by
    simp only [←Complex.real_smul]
    simp_rw [smul_sub]
    rw [integral_sub hi (b.integrable_normed.smul_const _),b.integral_normed_smul]
  rw [dist_eq_norm,he]
  refine (bump_norm b (K:=ε/2) (fun z hz=>?_)).trans_lt (by linarith)
  have hz':dist (y+z) y<d:=by
    rw [dist_eq_norm,show y+z-y=z by abel]
    exact hz.trans_lt hn
  exact (hclose hz').le
#print axioms XuGap.actualTimePointCoreRead_cont
#print axioms XuGap.actualTimeMollified_coreMatrix
#print axioms XuGap.actualTimePointCore_matrix
end XuGap
