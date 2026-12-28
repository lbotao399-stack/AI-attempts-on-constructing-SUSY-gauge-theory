import XuGap.ActualPointTimeBlocks
import XuGap.ActualCenterPointTransport
import XuGap.ActualCompactSmearRegular
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace XuGap
open ActualUltraPreHilbert
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:PointForm S.resolution.pieces)
 (hTranslate:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
include hTranslate in
theorem actualCenterTime_integrand_read (y:Spatial) (j k:ℕ) (t:ℝ):
    actualPointTimeIntegrand F y j k t=
      S.resolution.band j*physicalPoint F (2+(j:ℝ)+k) ((2*t) • axis 0+spaceVector y)*S.resolution.band k:=by
  let E:=2+(j:ℝ)+k
  let z:Momentum:=(2*t) • axis 0
  have hz:((1/2:ℝ)⁻¹) • (t • axis 0)=z:=by unfold z; rw [smul_smul];norm_num
  have hzn:((1/2:ℝ)⁻¹) • -(t • axis 0)= -z:=by rw [smul_neg,hz]
  have h1:actualEnergyWindow S (1/2) (2*j)=S.resolution.band j:=actualEvenWindow_half_resolution S j
  have h2:actualEnergyWindow S (1/2) (2*k)=S.resolution.band k:=actualEvenWindow_half_resolution S k
  have hc:Commute (S.resolution.band j) (S.move z):=actualSpectralRead_commMove S (slice_bounded j) z
  unfold actualPointTimeIntegrand actualWindowWave
  rw [hz,hzn,h1,h2,actualCenterPoint_transport F hTranslate _ (z+spaceVector y),S.transport_add,
    ←actualCenterPoint_transport F hTranslate _ (spaceVector y),S.transport_apply]
  simp only [mul_assoc]
  rw [←mul_assoc (S.move z),←mul_assoc (S.resolution.band j),hc.eq]
include hTranslate in
theorem actualCenterTime_integrand_matrix (y:Spatial) (j k:ℕ) (t:ℝ) (u v:H):
    ⟪u,actualPointTimeIntegrand F y j k t v⟫_ℂ=
      F.read ((2*t) • axis 0+spaceVector y)
        ⟨S.resolution.band j u,S.resolution.band_smooth j u⟩
        ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩:=by
  rw [actualCenterTime_integrand_read F hTranslate y j k t,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ←actualSpectralSlice_hermitian (S:=S) j,physicalPoint_element]
  have h1:(S.input (2+(j:ℝ)+k)).includeBand (S.resolution.band j u)=
      ⟨S.resolution.band j u,S.resolution.band_smooth j u⟩:=Subtype.ext (actualPhysicalBand_low_cut S j _ (by linarith [Nat.cast_nonneg (α:=ℝ) k]) u)
  have h2:(S.input (2+(j:ℝ)+k)).includeBand (S.resolution.band k v)=
      ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩:=Subtype.ext (actualPhysicalBand_low_cut S k _ (by linarith [Nat.cast_nonneg (α:=ℝ) j]) v)
  rw [h1,h2]
#print axioms XuGap.actualCenterTime_integrand_read
#print axioms XuGap.actualCenterTime_integrand_matrix
end XuGap
