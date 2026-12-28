import XuGap.ActualBoostShellEstimate
noncomputable section
open MeasureTheory Real Filter Topology Set Metric
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (K:ActualOperators8Labels X.fields) (i:ι) (hi:X.fields.parity i=true)
 (j:ℝ)
 (hBoost:∀ τ:ℝ,0<τ→τ≤1→∃ a:L,
      X.action.momentum a=rapidityMap actualLongitudinalAxis τ∧
      ∀ x u v,(X.fields.form i).read x u v=(↑(τ^j):ℂ)*(X.fields.form i).read
        (X.action.position a x) (X.action.transform a u) (X.action.transform a v))
set_option maxHeartbeats 1000000 in
include K hi hBoost in
theorem actualOddBoost_uniformPowers {R D:ℝ} (hR:0<R) (hD:0<D) (f:𝓢(Momentum,ℂ))
    (hSupp:∀ k:Momentum,f k≠0→‖k‖≤R):
    ∃ A V:ℝ,0≤A∧0≤V∧∀ E₀:ℝ,0<E₀→∃ C:ℝ,0≤C∧∀ s L₀:ℝ,0<s→0<L₀→L₀/s=E₀→
      ∀ E θ:ℝ,0<E→0<θ→E*s≤1→θ≤D*(E*s)→
        ‖shellRead f θ (S.moving (physicalPoint (X.fields.form i) (E*L₀) 0) (E*L₀) 1)‖≤
        A*√(V+C*√(2*(E*L₀)))*(E*s)^(j+1)*(θ/(E*s))^((3:ℝ)/2):=by
  obtain ⟨b,hb⟩:=actualFixedTransferTime_undo (H:=H) (mul_pos hR hD)
  let T:=timeDilate (timeBump b) 2
  have hf:Function.support ⇑T⊆closedBall (0:ℝ) (b.rOut/2):=by unfold T;simpa using timeBump_support b 1
  let U:=(actualPointTimeMap (X.fields.form i) T 0).linear S.resolution
  let Ustar:=(actualPointTimeMap (X.fields.form (X.fields.conjugate i)) (actualConjugateTimeTest T) 0).linear S.resolution
  let V:=‖U X.fields.vacuum‖^2+‖Ustar X.fields.vacuum‖^2
  let B:=volume.real (closedBall (0:Spatial) (6*(1+2*(b.rOut/2))))
  let J:=∫ x:Spatial,‖spatialKernel x‖^2
  have hB:0≤B:=ENNReal.toReal_nonneg
  have hJ:0≤J:=integral_nonneg fun _=>sq_nonneg _
  let A:=2*shellCost f*√(B*J)*R^((3:ℝ)/2)
  have hShell:=shellCost_nonneg f
  refine ⟨A,V,by unfold A;positivity,by unfold V;positivity,fun E₀ hE₀=>?_⟩
  obtain ⟨C,hC,hRef⟩:=actualTimeOdd_refinedLimit X K i hi T hf (E:=E₀) hE₀
  refine ⟨C,hC,fun s L₀ hs hLs hRatio E θ hE hθ hsmall hθτ=>?_⟩
  subst E₀
  let τ:=E*s
  have ht:0<τ:=mul_pos hE hs
  obtain ⟨a,ha,hEigen⟩:=hBoost τ ht hsmall
  let w:=boostWidths τ (R*θ)
  have hw:∀ k,0<w k:=boost_widths_pos ht (mul_pos hR hθ)
  let g:=boxKernel spatialKernel w 0
  have hg:=boxKernel_integrable spatialKernel hw 0
  let M:=w 0*w 1*w 2
  have hM:0≤M:=mul_nonneg (mul_nonneg (hw 0).le (hw 1).le) (hw 2).le
  let K₀:=(V+C*√(2*(E*L₀)))*B*J*M
  have hV:0≤V+C*√(2*(E*L₀)):=by unfold V;positivity
  have hK:0≤K₀:=by unfold K₀;positivity
  have hR' (v:H):‖∫ y,g y • (actualSpatialOdd S U y
        (actualCropCore (E:=L₀/s) (div_pos hLs hs) (-(E*L₀)) (E*L₀) (-(E*L₀)) (E*L₀) S v):H)‖^2≤K₀*‖v‖^2:=by
    have h:=hRef (-(E*L₀)) (E*L₀) (-(E*L₀)) (E*L₀) (δ:=2*(E*L₀)) (by positivity)
      (by linarith) (by linarith) g (boxKernel_cont _ _ _) hg.1 hg.2 v
    change _≤(V+C*√(2*(E*L₀)))*‖v‖^2*(B*∫ x,‖g x‖^2) at h
    unfold g at h
    rw [boxKernel_square spatialKernel hw 0] at h
    exact h.trans_eq (by unfold K₀ J M;ring)
  have hTime (k:Momentum) (hk:f (θ⁻¹ • k)≠0):|⟪actualBoostTimeAxis τ,k⟫_ℝ|≤R*D:=by
    have h:=hSupp _ hk
    rw [norm_smul,norm_inv,Real.norm_of_nonneg hθ.le,inv_mul_eq_div,div_le_iff₀ hθ] at h
    rw [actualBoostTimeAxis_inner]
    refine (actualTransferBoost_time τ ht hsmall h).trans ?_
    rw [div_le_iff₀ ht]
    exact (mul_le_mul_of_nonneg_left hθτ hR.le).trans_eq (by ring)
  have h1:=hb S (E*L₀) (mul_nonneg hE.le hLs.le) (actualBoostTimeAxis τ)
    (physicalPoint (X.fields.form i) (E*L₀) 0) f θ hTime
  have h2:=actualBoostShell_averaged X i i a τ ha (↑(τ^j):ℂ) hEigen b hE hs hLs rfl hsmall hR hθ f hSupp K₀ hK hR'
  refine h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num)) |>.trans_eq ?_
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity:0≤τ^j)]
  have hS :√K₀=√(V+C*√(2*(E*L₀)))*√(B*J)*√M:=by
    unfold K₀
    rw [show (V+C*√(2*(E*L₀)))*B*J*M=((V+C*√(2*(E*L₀)))*(B*J))*M by ring,
      Real.sqrt_mul (mul_nonneg hV (mul_nonneg hB hJ)),Real.sqrt_mul hV]
  rw [hS]
  calc
    _ = 2*shellCost f*√(B*J)*√(V+C*√(2*(E*L₀)))*(τ^j*√M):=by ring
    _ = _ :=by
      unfold M w
      rw [boost_volume ht (mul_pos hR hθ) j,mul_div_assoc,Real.mul_rpow hR.le (div_nonneg hθ.le ht.le)]
      unfold A τ
      ring
#print axioms XuGap.actualOddBoost_uniformPowers
end XuGap
