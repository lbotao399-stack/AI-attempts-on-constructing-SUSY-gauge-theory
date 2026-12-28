import XuGap.ActualCenterTimeUniformGraph
import XuGap.ActualBlockMapPhysicalRead
import XuGap.ActualGraphConverges
noncomputable section
open MeasureTheory Filter Topology Real
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:PointForm S.resolution.pieces)
 {K:ℝ} {d:ℕ} (hK:0≤K)
 (hPoly:∀ e:ℝ,0≤e→∀ x:Momentum,‖physicalPoint F e x‖≤K*(1+e)^d)
 (hTranslate:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
 (f:TimeTest) (y:Spatial) (U:Module.End ℂ S.resolution.smooth)
 (hRead:∀ u v:S.resolution.smooth,⟪(u:H),(U v:H)⟫_ℂ=
    ∫ t:ℝ,f t*F.read ((2*t) • axis 0+spaceVector y) u v)
include hTranslate hRead in
theorem actualOriginalCenterTime_slice (j k:ℕ) (v:H):
    S.resolution.band j (U ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩:H)=
      actualPointTimeBlock F f y j k v:=by
  apply ext_inner_left ℂ
  intro u
  rw [←actualSpectralSlice_hermitian (S:=S) j]
  change ⟪((⟨S.resolution.band j u,S.resolution.band_smooth j u⟩:S.resolution.smooth):H),_⟫_ℂ=_
  rw [hRead,actualPointTimeBlock,ContinuousLinearMap.integral_apply (actualPointTime_integrable F f y j k)]
  have hI:Integrable (fun t:ℝ=>(f t • actualPointTimeIntegrand F y j k t) v):=
    (ContinuousLinearMap.apply ℂ H v).integrable_comp (actualPointTime_integrable F f y j k)
  rw [←integral_inner hI]
  apply integral_congr_ae
  filter_upwards with t
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,actualCenterTime_integrand_matrix F hTranslate y j k t u v]
variable (V:Module.End ℂ S.resolution.smooth)
 (hAdj:∀ u v:S.resolution.smooth,⟪(U u:H),(v:H)⟫_ℂ=⟪(u:H),(V v:H)⟫_ℂ)
include hTranslate hRead hAdj in
theorem actualOriginalCenterTime_eqMap:
    U=(actualPointTimeMap F f y).linear S.resolution:=by
  let A:CoreField S.resolution.smooth:={act:=U,back:=V,formal:=hAdj}
  symm
  unfold actualPointTimeMap
  apply actualBlockMap_eq_physical _ _ _ _ A
  · intro j k u v
    rw [←actualOriginalCenterTime_slice F hTranslate f y U hRead j k v,←actualSpectralSlice_hermitian (S:=S) j]
  · exact actualSpectralSlice_hermitian
include hK hPoly hTranslate hRead hAdj in
theorem actualOriginalCenterTime_uniformGraph (p:ℕ) (v:S.resolution.smooth):
    S.resolution.pieces.p p (U v)≤
      2*(actualCenterTimeRowCost K d (p+d) f*2^d)*S.resolution.pieces.p (p+d+2) v:=by
  rw [actualOriginalCenterTime_eqMap F hTranslate f y U hRead V hAdj]
  exact actualCenterTime_uniformGraph F hK hPoly f y p v
#print axioms XuGap.actualOriginalCenterTime_slice
#print axioms XuGap.actualOriginalCenterTime_eqMap
#print axioms XuGap.actualOriginalCenterTime_uniformGraph
end XuGap
