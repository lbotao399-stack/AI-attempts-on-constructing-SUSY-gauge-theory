import XuGap.ActualCenterBoostShellEstimate
import XuGap.ActualFixedTransferTimeUndo
import XuGap.ActualOddCoarseLocalLimit
noncomputable section
open MeasureTheory Real Filter Topology Set Metric
open scoped InnerProductSpace SchwartzMap
namespace XuGap
open ActualUltraPreHilbert
variable {H L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (A₀:LorentzAction S L)
 (F:PointForm S.resolution.pieces)
variable
 (hTranslate:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
 (j:ℝ)
 (hBoost:∀ τ:ℝ,0<τ→τ≤1→∃ a:L,
      A₀.momentum a=rapidityMap actualLongitudinalAxis τ∧
      ∀ x u v,F.read x u v=(↑(τ^j):ℂ)*F.read
        (A₀.position a x) (A₀.transform a u) (A₀.transform a v))
 {R D:ℝ} (b:ContDiffBump (0:ℝ))
 (hb:∀ (S:JointSpectrum H) (E:ℝ) (_he:0≤E) (u:Momentum)
      (Y:H→L[ℂ] H) (f:𝓢(Momentum,ℂ)) (τ:ℝ),
      (∀ k:Momentum,f (τ⁻¹ • k)≠0→|⟪u,k⟫_ℝ|≤R*D)→
      ‖shellRead f τ (S.moving Y E 1)‖≤
        2*‖timeAverage b (actualTimeBand S E u) (shellRead f τ (S.moving Y E 1))‖)
 {M N r₀:ℝ} (hM:0≤M) (hN:0≤N)
 (U Ustar:Module.End ℂ S.resolution.smooth)
 (hRead:∀ y:Spatial,∀ u v:S.resolution.smooth,
    ⟪(u:H),(actualSpatialOdd S U y v:H)⟫_ℂ=
      ∫ t:ℝ,(b.normed volume t:ℂ)*F.read (t • axis 0+spaceVector y) u v)
 (hAdj:∀ u v:S.resolution.smooth,⟪(U u:H),(v:H)⟫_ℂ=⟪(u:H),(Ustar v:H)⟫_ℂ)
 (hU:ActualSeminormRegular S U) (hUstar:ActualSeminormRegular S Ustar)
 (hSpatial:∀ x y:Spatial,6*r₀<‖y-x‖→actualSpatialOdd S Ustar x*actualSpatialOdd S U y+actualSpatialOdd S U y*actualSpatialOdd S Ustar x=0)
 (hAcut:∀ x:Spatial,∀ v:H,‖actualSpatialOdd S U x (originalSmoothCut S 1 v)‖≤M*‖v‖)
 (hBcut:∀ x:Spatial,∀ v:H,‖actualSpatialOdd S Ustar x (originalSmoothCut S 1 v)‖≤N*‖v‖)
set_option maxHeartbeats 1000000 in
include hTranslate hRead hAdj hU hUstar hSpatial hAcut hBcut hBoost hb hM hN in
theorem actualCenterOddBoost_uniformCoarse7 (hR:0<R) (_hD:0<D) (f:𝓢(Momentum,ℂ))
    (hSupp:∀ k:Momentum,f k≠0→‖k‖≤R)
    {E s L₀:ℝ} (hE:0<E) (hs:0<s) (hLs:0<L₀) (hsmall:E*L₀≤1) (hsl:s≤D*L₀):
    ‖shellRead f (E*s) (S.moving (physicalPoint F (E*L₀) 0) (E*L₀) 1)‖≤
      2*shellCost f*√((M^2+N^2)*volume.real (closedBall (0:Spatial) (6*r₀))*(∫ x:Spatial,‖spatialKernel x‖^2))*
        R^((3:ℝ)/2)*(E*L₀)^(j+1)*(s/L₀)^((3:ℝ)/2):=by
  let V:=M^2+N^2
  let B:=volume.real (closedBall (0:Spatial) (6*r₀))
  let J:=∫ x:Spatial,‖spatialKernel x‖^2
  have hB:0≤B:=ENNReal.toReal_nonneg
  have hJ:0≤J:=integral_nonneg fun _=>sq_nonneg _
  let τ:=E*L₀
  have ht:0<τ:=mul_pos hE hLs
  obtain ⟨a,ha,hEigen⟩:=hBoost τ ht hsmall
  let w:=boostWidths τ (R*(E*s))
  have hw:∀ k,0<w k:=boost_widths_pos ht (mul_pos hR (mul_pos hE hs))
  let g:=boxKernel spatialKernel w 0
  have hg:=boxKernel_integrable spatialKernel hw 0
  let W:=w 0*w 1*w 2
  have hW:0≤W:=mul_nonneg (mul_nonneg (hw 0).le (hw 1).le) (hw 2).le
  let K₀:=V*B*J*W
  have hV:0≤V:=by unfold V;positivity
  have hK:0≤K₀:=by unfold K₀;positivity
  have hR' (v:H):‖∫ y,g y • (actualSpatialOdd S U y
        (actualCropCore (E:=L₀/L₀) (div_pos hLs hLs) (-(E*L₀)) (E*L₀) (-(E*L₀)) (E*L₀) S v):H)‖^2≤K₀*‖v‖^2:=by
    have h:=actualOdd_coarseLocalLimit U Ustar hAdj hU hUstar (E:=1) (by norm_num) hSpatial hM hN hAcut hBcut
      (-(E*L₀)) (E*L₀) (-(E*L₀)) (E*L₀) g (boxKernel_cont _ _ _) hg.1 hg.2 v
    unfold g at h
    rw [boxKernel_square spatialKernel hw 0] at h
    have hh:=h.trans_eq (show _=K₀*‖v‖^2 by unfold K₀ V B J W;ring)
    simpa only [div_self hLs.ne'] using hh
  have hTime (k:Momentum) (hk:f ((E*s)⁻¹ • k)≠0):|⟪actualBoostTimeAxis τ,k⟫_ℝ|≤R*D:=by
    have h:=hSupp _ hk
    rw [norm_smul,norm_inv,Real.norm_of_nonneg (mul_pos hE hs).le,inv_mul_eq_div,div_le_iff₀ (mul_pos hE hs)] at h
    rw [actualBoostTimeAxis_inner]
    refine (actualTransferBoost_time τ ht hsmall h).trans ?_
    rw [div_le_iff₀ ht]
    exact (mul_le_mul_of_nonneg_left (show E*s≤D*τ by unfold τ; nlinarith [mul_le_mul_of_nonneg_left hsl hE.le]) hR.le).trans_eq (by ring)
  have h1:=hb S (E*L₀) (mul_nonneg hE.le hLs.le) (actualBoostTimeAxis τ)
    (physicalPoint F (E*L₀) 0) f (E*s) hTime
  have h2:=actualCenterBoostShell_averaged F F hTranslate A₀ a τ ha (↑(τ^j):ℂ) hEigen b U hRead hU hE hLs hLs rfl hsmall hR (mul_pos hE hs) f hSupp K₀ hK hR'
  refine h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num)) |>.trans_eq ?_
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity:0≤τ^j)]
  have hS :√K₀=√(V*B*J)*√W:=by
    unfold K₀
    rw [Real.sqrt_mul (by positivity:0≤V*B*J)]
  rw [hS]
  calc
    _ = 2*shellCost f*√(V*B*J)*(τ^j*√W):=by ring
    _ = _ :=by
      unfold W w
      rw [boost_volume ht (mul_pos hR (mul_pos hE hs)) j,mul_div_assoc,Real.mul_rpow hR.le (div_nonneg (mul_pos hE hs).le ht.le)]
      rw [show E*s/τ=s/L₀ by unfold τ;field_simp;ring]
      unfold V B J τ
      ring
#print axioms XuGap.actualCenterOddBoost_uniformCoarse7
end XuGap
