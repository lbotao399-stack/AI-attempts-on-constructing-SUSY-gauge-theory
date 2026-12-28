import XuGap.ActualCenterTimeBlockRead
import XuGap.ActualTimePointCoreMatrix
noncomputable section
open MeasureTheory Filter Topology Real
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:PointForm S.resolution.pieces)
 (hTranslate:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
 (b:ContDiffBump (0:ℝ))
include hTranslate in
theorem actualCenterTime_block_matrix (y:Spatial) (j k:ℕ) (u v:H):
    ⟪u,actualPointTimeBlock F (timeDilate (timeBump b) 2) y j k v⟫_ℂ=
       ∫ t:ℝ,(b.normed volume t:ℂ)*F.read (t • axis 0+spaceVector y)
        ⟨S.resolution.band j u,S.resolution.band_smooth j u⟩
        ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩:=by
  let f:=timeDilate (timeBump b) 2
  unfold actualPointTimeBlock
  have hi:=actualPointTime_integrable F f y j k
  rw [ContinuousLinearMap.integral_apply hi]
  have hv:Integrable (fun t:ℝ=>(f t • actualPointTimeIntegrand F y j k t) v):=
    (ContinuousLinearMap.apply ℂ H v).integrable_comp hi
  rw [←integral_inner hv]
  have h (t:ℝ):⟪u,(f t • actualPointTimeIntegrand F y j k t) v⟫_ℂ=
      f t*F.read ((2*t) • axis 0+spaceVector y)
        ⟨S.resolution.band j u,S.resolution.band_smooth j u⟩
        ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩:=by
    rw [ContinuousLinearMap.smul_apply,inner_smul_right,actualCenterTime_integrand_matrix F hTranslate]
  simp_rw [h]
  let G (t:ℝ):ℂ:=(b.normed volume t:ℂ)*F.read (t • axis 0+spaceVector y)
        ⟨S.resolution.band j u,S.resolution.band_smooth j u⟩
        ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩
  have he (t:ℝ):f t*F.read ((2*t) • axis 0+spaceVector y)
        ⟨S.resolution.band j u,S.resolution.band_smooth j u⟩
        ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩=(2:ℝ) • G (2*t):=by
    unfold G f
    rw [timeDilate_apply (timeBump b) (by norm_num : 0<(2:ℝ))]
    exact smul_mul_assoc (2:ℝ) _ _
  simp_rw [he]
  exact time_change_scale G (by norm_num)
#print axioms XuGap.actualCenterTime_block_matrix
end XuGap
