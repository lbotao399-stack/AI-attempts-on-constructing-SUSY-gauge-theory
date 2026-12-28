import XuGap.ActualCenterTimeUniformBand
import XuGap.ActualRapidBlockConvergence
noncomputable section
open MeasureTheory Real Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:PointForm S.resolution.pieces)
 {K:ℝ} {d:ℕ} (hK:0≤K)
 (hPoly:∀ e:ℝ,0≤e→∀ x:Momentum,‖physicalPoint F e x‖≤K*(1+e)^d)
 (f:TimeTest) (y:Spatial)
include hK hPoly in
theorem actualCenterTime_uniformWeightedRow (p j k:ℕ):
    (1+(j:ℝ))^p*‖actualPointTimeBlock F f y j k‖≤
      (actualCenterTimeRowCost K d (p+d) f*2^d)*(1+(k:ℝ))^(p+d):=by
  let C:=actualCenterTimeRowCost K d (p+d) f
  have hC:0≤C:=by unfold C actualCenterTimeRowCost;have :=weightIntegral_nonneg (volume:Measure ℝ);have :=apply_nonneg (blockTest volume (1:ℝ) (p+d)) f;positivity
  have h:=actualCenterTime_uniformRow F hK hPoly f (p+d) y j k
  let w:=1+|(j:ℝ)-k|
  have hw:0<w:=by unfold w; positivity
  have h0:1+(j:ℝ)≤(1+(k:ℝ))*w:=by
    unfold w
    nlinarith [le_abs_self ((j:ℝ)-k),abs_nonneg ((j:ℝ)-k),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (abs_nonneg ((j:ℝ)-k))]
  have h1:1+(j:ℝ)+k≤2*((1+(k:ℝ))*w):=by
    unfold w at *
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (abs_nonneg ((j:ℝ)-k)),abs_nonneg ((j:ℝ)-k)]
  have hnorm:‖actualPointTimeBlock F f y j k‖≤C*(1+(j:ℝ)+k)^d/w^(p+d):=by
    rw [le_div_iff₀ (by positivity)]
    simpa [C,w,mul_comm] using h
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h0 p)
    (hnorm.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 d) hC) (by positivity)))
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow,mul_pow,mul_pow,pow_add,pow_add]
  field_simp
  ring
include hK hPoly in
theorem actualCenterTime_uniformGraph (p:ℕ) (v:S.resolution.smooth):
    S.resolution.pieces.p p ((actualPointTimeMap F f y).linear S.resolution v)≤
      2*(actualCenterTimeRowCost K d (p+d) f*2^d)*S.resolution.pieces.p (p+d+2) v:=by
  unfold actualPointTimeMap
  apply actualBlockMap_uniform_pBound
  · unfold actualCenterTimeRowCost
    have :=weightIntegral_nonneg (volume:Measure ℝ)
    have :=apply_nonneg (blockTest volume (1:ℝ) (p+d)) f
    positivity
  · exact actualCenterTime_uniformWeightedRow F hK hPoly f y p
#print axioms XuGap.actualCenterTime_uniformWeightedRow
#print axioms XuGap.actualCenterTime_uniformGraph
end XuGap