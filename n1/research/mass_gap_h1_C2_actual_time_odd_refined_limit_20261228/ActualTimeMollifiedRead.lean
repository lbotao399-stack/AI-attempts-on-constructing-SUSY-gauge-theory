import XuGap.ActualTimeMollifiedProfile
import XuGap.ActualPointTimeRead
import XuGap.TimeFrequency
noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι) (i:ι) (f:TimeTest)
theorem actualPointTime_block_matrix (y:Spatial) (j k:ℕ) (u v:H):
    ⟪u,actualPointTimeBlock (X.fields.form i) f y j k v⟫_ℂ=
      ∫ t:ℝ,f t*((X.fields.form i).read ((2*t) • axis 0+spaceVector y)
        ⟨S.resolution.band j u,S.resolution.band_smooth j u⟩
        ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩):=by
  unfold actualPointTimeBlock
  rw [ContinuousLinearMap.integral_apply (actualPointTime_integrable _ _ _ _ _)]
  have hi:Integrable (fun t:ℝ=>(f t • actualPointTimeIntegrand (X.fields.form i) y j k t) v):=
    (ContinuousLinearMap.apply ℂ H v).integrable_comp (actualPointTime_integrable _ _ _ _ _)
  rw [←integral_inner hi]
  apply integral_congr_ae
  filter_upwards with t
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,actualPointTime_integrand_matrix X i]
theorem actualPointTimeSpatial_matrix (y:Spatial) (n j k:ℕ) (u v:H):
    ⟪u,actualPointTimeSpatialBlock X i f y n j k v⟫_ℂ=
      ∫ z:Spatial,((actualSpatialMollifier n).normed volume z:ℂ)*
        ∫ t:ℝ,f t*((X.fields.form i).read ((2*t) • axis 0+spaceVector (y+z))
        ⟨S.resolution.band j u,S.resolution.band_smooth j u⟩
        ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩):=by
  unfold actualPointTimeSpatialBlock
  rw [ContinuousLinearMap.integral_apply (actualPointTimeSpatial_integrable X i f y n j k)]
  have hi:Integrable (fun z:Spatial=>((actualSpatialMollifier n).normed volume z •
    actualPointTimeBlock (X.fields.form i) f (y+z) j k) v):=
    (ContinuousLinearMap.apply ℂ H v).integrable_comp (actualPointTimeSpatial_integrable X i f y n j k)
  rw [←integral_inner hi]
  apply integral_congr_ae
  filter_upwards with z
  rw [ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_right,actualPointTime_block_matrix X i f]
theorem actualTimeMollified_matrix (n j k:ℕ) {r:ℝ}
    (hf:Function.support ⇑f⊆closedBall (0:ℝ) r) (y:Spatial) (u v:H):
    ⟪u,actualPointTimeSpatialBlock X i f y n j k v⟫_ℂ=
      ⟪S.resolution.band j u,((X.fields.smear i (actualTimeMollifiedProfile n f hf y)).act
        ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩:H)⟫_ℂ:=by
  let U:S.resolution.smooth:=⟨S.resolution.band j u,S.resolution.band_smooth j u⟩
  let V:S.resolution.smooth:=⟨S.resolution.band k v,S.resolution.band_smooth k v⟩
  let F:=X.fields.form i
  let a:=actualTimeMollifiedProfile n f hf y
  have ha:HasCompactSupport (⇑a:Momentum→ℂ):=actualTimeMollifiedProfile_compact n f hf y
  change ⟪u,actualPointTimeSpatialBlock X i f y n j k v⟫_ℂ=⟪(U:H),((X.fields.smear i a).act V:H)⟫_ℂ
  rw [X.fields.sample i a ha]
  let G (x:Momentum):=a x*F.read x U V
  have hG:Integrable G:=(a.continuous.mul (F.continuous U V)).integrable_of_hasCompactSupport ha.mul_right
  change _=∫ x,G x
  rw [←integral_add_right_eq_self G (spaceVector y)]
  rw [actualTimeSpatial_integral_spatialFirst _ (hG.comp_add_right _),actualPointTimeSpatial_matrix X i f]
  apply integral_congr_ae
  filter_upwards with z
  let b:ℂ:=((actualSpatialMollifier n).normed volume z:ℂ)
  let W (t:ℝ):=F.read (t • axis 0+spaceVector (y+z)) U V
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
#print axioms XuGap.actualPointTime_block_matrix
#print axioms XuGap.actualPointTimeSpatial_matrix
#print axioms XuGap.actualTimeMollified_matrix
end XuGap
