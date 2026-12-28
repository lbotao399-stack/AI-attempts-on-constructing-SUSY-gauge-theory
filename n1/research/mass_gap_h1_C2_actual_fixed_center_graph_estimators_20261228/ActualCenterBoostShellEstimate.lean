import XuGap.ActualCenterBoostTimeBox
import XuGap.ActualCenterBoostTimeTransport
import XuGap.ActualLongitudinalBoostGrid
import XuGap.ActualBoostShellIntegral
noncomputable section
open MeasureTheory Real Filter Topology Set
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H}
 (F G:PointForm S.resolution.pieces)
 (hTranslate:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
 (A:LorentzAction S L) (a:L) (τ:ℝ) (ha:A.momentum a=rapidityMap actualLongitudinalAxis τ)
 (c:ℂ)
 (hEigen:∀ x u v,F.read x u v=c*G.read (A.position a x) (A.transform a u) (A.transform a v))
 (b:ContDiffBump (0:ℝ))
 (D:Module.End ℂ S.resolution.smooth)
 (hRead:∀ y:Spatial,∀ u v:S.resolution.smooth,
    ⟪(u:H),(actualSpatialOdd S D y v:H)⟫_ℂ=
      ∫ t:ℝ,(b.normed volume t:ℂ)*G.read (t • axis 0+spaceVector y) u v)
 (hReg:ActualSeminormRegular S D)
set_option maxHeartbeats 1000000 in
include hTranslate ha hEigen hRead hReg in
theorem actualCenterBoostShell_averaged {E s L₀ R θ:ℝ} (hE:0<E) (hs:0<s) (hLs:0<L₀)
    (hτ:τ=E*s) (hsmall:τ≤1) (hR:0<R) (hθ:0<θ)
    (f:𝓢(Momentum,ℂ)) (hSupp:∀ k:Momentum,f k≠0→‖k‖≤R)
    (K₀:ℝ) (hK:0≤K₀)
    (hRefined:∀ v:H,
      ‖∫ y,boxKernel spatialKernel (boostWidths τ (R*θ)) 0 y •
        (actualSpatialOdd S D
            y (actualCropCore (E:=L₀/s) (div_pos hLs hs) (-(E*L₀)) (E*L₀) (-(E*L₀)) (E*L₀) S v):H)‖^2≤K₀*‖v‖^2):
    ‖timeAverage b (actualTimeBand S (E*L₀) (actualBoostTimeAxis τ))
      (shellRead f θ (S.moving (physicalPoint F (E*L₀) 0) (E*L₀) 1))‖≤
      shellCost f*(‖c‖*√K₀):=by
  let Y:=physicalPoint F (E*L₀) 0
  let Q:=S.moving Y (E*L₀) 1
  let T:=timeAverage b (actualTimeBand S (E*L₀) (actualBoostTimeAxis τ))
  let w:=boostWidths τ (R*θ)
  let g:=boxKernel spatialKernel w 0
  let mixed (x:Momentum) (y:Spatial):=Q (x+(A.position a).symm (spaceVector y))
  have ht:0<τ:=by rw [hτ];exact mul_pos hE hs
  have hw:∀ k,0<w k:=boost_widths_pos ht (mul_pos hR hθ)
  have hg:Integrable g:=(boxKernel_integrable spatialKernel hw 0).1
  obtain ⟨grid⟩:=band_grid (mul_nonneg hE.le hLs.le)
  let O:=actualBoostGrid_orbit A grid Y (mul_nonneg hE.le hLs.le) τ a ha
  have hb:∀ x,mixed x 0=Q x:=by intro x;unfold mixed;rw [map_zero,map_zero,add_zero]
  have hc:Continuous (Function.uncurry mixed):=
    (S.moving_regular Y (mul_nonneg hE.le hLs.le) 1).cont.comp
      (continuous_fst.add (((A.position a).symm.toLinearMap.continuous_of_finiteDimensional.comp spaceVector.continuous).comp continuous_snd))
  have hM (x:Momentum) (y:Spatial):‖mixed x y‖≤‖Y‖:=by
    unfold mixed Q
    rw [S.moving_eq]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (S.bandWave_norm _ _)).trans ((norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (S.bandWave_norm _ _))))
  have hCov (x:Momentum) (y:Spatial):T (mixed x y)=
      S.transport x (actualCenterBoostTimePoint F A a τ b (E*L₀) y):=by
    unfold mixed Q Y T actualCenterBoostTimePoint JointSpectrum.moving
    rw [one_smul,show compressed (S.cut (E*L₀)) (physicalPoint F (E*L₀) 0)=
        physicalPoint F (E*L₀) 0 from physicalPoint_nested _ le_rfl _,
      ←actualCenterPoint_transport F hTranslate _ _,actualCenterBoostPoint_timeAverage_shift F hTranslate A a τ ha _ (mul_nonneg hE.le hLs.le)]
  change ‖T (shellRead f θ Q)‖≤_
  rw [←show (fun x=>mixed x 0)=Q from funext hb]
  have hBox:=actualCenterBoostTimePoint_box F G hTranslate A a τ ha c hEigen b D hRead hReg hE hs hLs hτ hsmall g hg K₀ hK hRefined
  exact actualBoostShell_of_box ht hsmall hθ hR f hSupp mixed O hc ‖Y‖ hM T
    (actualCenterBoostTimePoint F A a τ b (E*L₀))
    (actualCenterBoostTimePoint_cont F hTranslate A a τ b (mul_nonneg hE.le hLs.le)) _
    (actualCenterBoostTimePoint_bound F hTranslate A a τ b _) hCov _ hBox
#print axioms XuGap.actualCenterBoostShell_averaged
end XuGap
