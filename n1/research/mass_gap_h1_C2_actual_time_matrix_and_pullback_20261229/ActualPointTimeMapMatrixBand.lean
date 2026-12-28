import XuGap.ActualCenterTimeBlockRead
import XuGap.ActualReadSliceGraph
import XuGap.ActualRapidBlockConvergence
import XuGap.ActualSeminormRegular
noncomputable section
open MeasureTheory Filter Topology Real
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:PointForm S.resolution.pieces)
 (hTranslate:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
 (f:TimeTest) (y:Spatial)
include hTranslate in
theorem actualPointTimeBlock_matrix_all (j k:ℕ) (u v:H):
    ⟪u,actualPointTimeBlock F f y j k v⟫_ℂ=
      ∫ t:ℝ,f t*F.read ((2*t) • axis 0+spaceVector y)
        ⟨S.resolution.band j u,S.resolution.band_smooth j u⟩
        ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩:=by
  rw [actualPointTimeBlock,ContinuousLinearMap.integral_apply (actualPointTime_integrable F f y j k)]
  have hI:Integrable (fun t:ℝ=>(f t • actualPointTimeIntegrand F y j k t) v):=
    (ContinuousLinearMap.apply ℂ H v).integrable_comp (actualPointTime_integrable F f y j k)
  rw [←integral_inner hI]
  apply integral_congr_ae
  filter_upwards with t
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,actualCenterTime_integrand_matrix F hTranslate y j k t u v]
include hTranslate in
theorem actualPointTimeMap_matrix_band (j k:ℕ) (u v:H):
    ⟪S.resolution.band j u,((actualPointTimeMap F f y).linear S.resolution
      ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩:H)⟫_ℂ=
      ∫ t:ℝ,f t*F.read ((2*t) • axis 0+spaceVector y)
        ⟨S.resolution.band j u,S.resolution.band_smooth j u⟩
        ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩:=by
  rw [actualSpectralSlice_hermitian (S:=S) j]
  change ⟪u,S.resolution.band j ((actualPointTimeMap F f y).value S.resolution
      ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩)⟫_ℂ=_
  rw [ActualRapidBandMap.value_on_band]
  unfold actualPointTimeMap
  rw [show (actualRapidBandMapOfBlocks S.resolution (actualPointTimeBlock F f y)
      (actualPointTime_block_left F f y) (actualPointTime_block_rows F f y)).column k=
      actualBlockColumn (actualPointTimeBlock F f y) k from rfl,
    actualBlockColumn_slice S.resolution (actualPointTimeBlock F f y) (actualPointTime_block_left F f y) (actualPointTime_block_rows F f y) j k]
  rw [actualPointTimeBlock_matrix_all F hTranslate f y j k u (S.resolution.band k v)]
  have h:⟨S.resolution.band k (S.resolution.band k v),S.resolution.band_smooth k (S.resolution.band k v)⟩=
      (⟨S.resolution.band k v,S.resolution.band_smooth k v⟩:S.resolution.smooth):=by
    apply Subtype.ext
    change S.resolution.band k (S.resolution.band k v)=S.resolution.band k v
    rw [S.resolution.diagonal,if_pos rfl]
  simp_rw [h]
#print axioms XuGap.actualPointTimeBlock_matrix_all
#print axioms XuGap.actualPointTimeMap_matrix_band
end XuGap
