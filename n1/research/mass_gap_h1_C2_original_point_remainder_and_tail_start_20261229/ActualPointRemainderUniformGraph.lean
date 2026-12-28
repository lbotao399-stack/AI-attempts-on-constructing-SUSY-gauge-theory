import XuGap.ActualPointRemainderGraph
noncomputable section
open MeasureTheory Filter Topology Real
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H) (F:PointForm S.resolution.pieces) (Fn:ℕ→PointForm S.resolution.pieces)
 {d:ℕ} (K:ℕ→ℝ) (hK:∀ n,0≤K n)
 (hWeighted:∀ n x u v,‖(Fn n).read x u v-F.read x u v‖≤K n*S.resolution.pieces.p d u*S.resolution.pieces.p d v)
 (M:ℝ) (hM:0≤M) (hMax:∀ n,K n≤M)
 (hT:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
 (hTn:∀ n x y u v,(Fn n).read (x+y) (S.translate y u) (S.translate y v)=(Fn n).read x u v)
 (f:TimeTest) (y:Spatial)
 (A B:Module.End ℂ S.resolution.smooth) (An Bn:ℕ→Module.End ℂ S.resolution.smooth)
 (hRead:∀ u v:S.resolution.smooth,⟪(u:H),(A v:H)⟫_ℂ=∫ t:ℝ,f t*F.read ((2*t) • axis 0+spaceVector y) u v)
 (hReadn:∀ (n:ℕ) (u v:S.resolution.smooth),⟪(u:H),(An n v:H)⟫_ℂ=∫ t:ℝ,f t*(Fn n).read ((2*t) • axis 0+spaceVector y) u v)
 (hAdj:∀ u v:S.resolution.smooth,⟪(A u:H),(v:H)⟫_ℂ=⟪(u:H),(B v:H)⟫_ℂ)
 (hAdjn:∀ (n:ℕ) (u v:S.resolution.smooth),⟪(An n u:H),(v:H)⟫_ℂ=⟪(u:H),(Bn n v:H)⟫_ℂ)
include hK hWeighted hM hMax hT hTn hRead hReadn hAdj hAdjn in
theorem actualPointRemainder_uniformGraph:ActualUniformSeminormRegular S An:=by
  have hBase:ActualSeminormRegular S A:=by
    rw [actualOriginalCenterTime_eqMap F hT f y A hRead B hAdj]
    exact actualRapidBandMap_semiregular S (actualPointTimeMap F f y)
  have hErr:ActualUniformSeminormRegular S (fun n=>An n-A):=by
    intro p
    let D:=2*(actualCenterTimeRowCost (M*2^(2*d)) (2*d) (p+2*d) f*2^(2*d))
    have h0:0≤weightIntegral (volume:Measure ℝ):=weightIntegral_nonneg (volume:Measure ℝ)
    have h1:0≤blockTest volume (1:ℝ) (p+2*d) f:=apply_nonneg _ _
    refine ⟨p+2*d+2,D,by unfold D actualCenterTimeRowCost;positivity,fun n v=>?_⟩
    have h:=actualPointRemainder_graphBound S F Fn K hK hWeighted hT hTn f y A B An Bn hRead hReadn hAdj hAdjn p n v
    change _≤D*_
    rw [LinearMap.sub_apply]
    refine h.trans ?_
    have hc:=hMax n
    unfold D actualCenterTimeRowCost
    gcongr
  have h:=ActualUniformSeminormRegular.add S hErr (ActualUniformSeminormRegular.constant S A hBase)
  convert h using 1
  funext n
  abel
#print axioms XuGap.actualPointRemainder_uniformGraph
end XuGap
