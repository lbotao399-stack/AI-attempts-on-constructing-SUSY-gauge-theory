import XuGap.ActualCenterTimeBlockMatrix
import XuGap.ActualOriginalFieldPolyRows
noncomputable section
open MeasureTheory Real Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
open ActualUltraPreHilbert
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:PointForm S.resolution.pieces)
 {K:ℝ} {d:ℕ} (hK:0≤K)
 (hPoly:∀ e:ℝ,0≤e→∀ x:Momentum,‖physicalPoint F e x‖≤K*(1+e)^d)
 (f:TimeTest)
def actualCenterTimeRowCost (K:ℝ) (d N:ℕ) (f:TimeTest):ℝ:=
  (9^N*weightIntegral (volume:Measure ℝ)*blockTest volume (1:ℝ) N f)*K*3^d
include hK hPoly in
theorem actualCenterTime_uniformRow (N:ℕ) (y:Spatial) (j k:ℕ):
    (1+|(j:ℝ)-k|)^N*‖actualPointTimeBlock F f y j k‖≤
      actualCenterTimeRowCost K d N f*(1+(j:ℝ)+k)^d:=by
  let C:=9^N*weightIntegral (volume:Measure ℝ)*blockTest volume (1:ℝ) N f
  have hC:0≤C:=by
    unfold C
    exact mul_nonneg (mul_nonneg (by positivity) (weightIntegral_nonneg (volume:Measure ℝ))) (apply_nonneg _ _)
  have h:=actualWindowTime_schwartz S (1/2) (by norm_num) (2*j) (2*k)
    (physicalPoint F (2+(j:ℝ)+k) (spaceVector y)) f N
  change (1+|((2*j:ℕ):ℝ)-((2*k:ℕ):ℝ)|)^N*‖actualPointTimeBlock F f y j k‖≤_ at h
  have hab:|(j:ℝ)-k|≤|((2*j:ℕ):ℝ)-((2*k:ℕ):ℝ)|:=by
    push_cast
    rw [←mul_sub,mul_comm,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    nlinarith [abs_nonneg ((j:ℝ)-k)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith only [hab]) _) (norm_nonneg _)).trans (h.trans ?_)
  have hP:=hPoly (2+(j:ℝ)+k) (by positivity) (spaceVector y)
  have hPow : (1+(2+(j:ℝ)+k))^d≤(3*(1+(j:ℝ)+k))^d:=by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) k]
  refine (mul_le_mul_of_nonneg_left (hP.trans (mul_le_mul_of_nonneg_left hPow hK)) hC).trans_eq ?_
  rw [mul_pow]
  unfold C actualCenterTimeRowCost
  ring
variable (hTranslate:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
 (b:ContDiffBump (0:ℝ)) (U:Module.End ℂ S.resolution.smooth)
 (hRead:∀ y:Spatial,∀ u v:S.resolution.smooth,
    ⟪(u:H),(actualSpatialOdd S U y v:H)⟫_ℂ=
      ∫ t:ℝ,(b.normed volume t:ℂ)*F.read (t • axis 0+spaceVector y) u v)
include hK hPoly hTranslate hRead in
theorem actualCenterTime_cutOne (y:Spatial) (v:H):
    ‖actualSpatialOdd S U y (originalSmoothCut S 1 v)‖≤
        2*actualCenterTimeRowCost K d (d+2) (timeDilate (timeBump b) 2)*‖v‖:=by
  let f:=timeDilate (timeBump b) 2
  let C:=actualCenterTimeRowCost K d (d+2) f
  let w:=actualSpatialOdd S U y (originalSmoothCut S 1 v)
  have h (j:ℕ):S.resolution.band j w=actualPointTimeBlock F f y j 0 v:=by
    apply ext_inner_left ℂ
    intro u
    rw [←actualSpectralSlice_hermitian (S:=S) j]
    have hc:originalSmoothCut S 1 v=⟨S.resolution.band 0 v,S.resolution.band_smooth 0 v⟩:=by
      apply Subtype.ext
      change S.cut 1 v=S.read (sliceSymbol 0) v
      rw [slice_zero];rfl
    change ⟪((⟨S.resolution.band j u,S.resolution.band_smooth j u⟩:S.resolution.smooth):H),(w:H)⟫_ℂ=_
    unfold w
    rw [hc,hRead,actualCenterTime_block_matrix F hTranslate b y j 0 u v]
  have hP:S.resolution.pieces.p 2 w≤C*‖v‖:=by
    apply S.resolution.pieces.least
    intro j
    change (1+(j:ℝ))^2*‖S.resolution.band j w‖≤_
    rw [h]
    have h:=actualCenterTime_uniformRow F hK hPoly f (d+2) y j 0
    simp only [Nat.cast_zero,sub_zero,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j),add_zero,pow_add] at h
    have hb:(1+(j:ℝ))^2*‖actualPointTimeBlock F f y j 0‖≤C:=by
      apply le_of_mul_le_mul_left _ (by positivity:0<(1+(j:ℝ))^d)
      rw [←mul_assoc]
      exact h.trans_eq (by unfold C;ring)
    exact (mul_le_mul_of_nonneg_left ((actualPointTimeBlock F f y j 0).le_opNorm v) (by positivity)).trans (by rw [←mul_assoc];gcongr)
  exact (S.resolution.norm_bound w).trans ((mul_le_mul_of_nonneg_left hP (by norm_num)).trans_eq (by unfold C f;ring))
#print axioms XuGap.actualCenterTime_uniformRow
#print axioms XuGap.actualCenterTime_cutOne
end XuGap
