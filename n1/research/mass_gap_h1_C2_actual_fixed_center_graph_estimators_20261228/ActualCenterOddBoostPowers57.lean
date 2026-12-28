import XuGap.ActualCenterOddBoostUniformPowers
noncomputable section
open MeasureTheory Filter Topology Real
open scoped SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (F:PointForm S.resolution.pieces)
 (hTranslate:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
 (hSource:∀ b:ContDiffBump (0:ℝ),Nonempty (ActualCenterOddTimeSource X F b))
 (j:ℝ)
 (hBoost:∀ τ:ℝ,0<τ→τ≤1→∃ a:L,
      X.action.momentum a=rapidityMap actualLongitudinalAxis τ∧
      ∀ x u v,F.read x u v=(↑(τ^j):ℂ)*F.read
        (X.action.position a x) (X.action.transform a u) (X.action.transform a v))
include hTranslate hSource hBoost in
theorem actualCenterOddBoost_refined5 {R:ℝ} (hR:0<R) (f:𝓢(Momentum,ℂ))
    (hSupp:∀ k:Momentum,f k≠0→‖k‖≤R):
    ∃ C₀:ℝ,0≤C₀∧∀ s L₀:ℝ,0<s→0<L₀→∀ ε:ℝ,0<ε→
      ∀ᶠ E:ℝ in 𝓝[>] 0,
        ‖shellRead f (E*s) (S.moving (physicalPoint F (E*L₀) 0) (E*L₀) 1)‖≤
          (C₀+ε)*(E*s)^(j+1):=by
  obtain ⟨A,V,hA,hV,h⟩:=actualCenterOddBoost_uniformPowers X F hTranslate hSource j hBoost hR (by norm_num:0<(1:ℝ)) f hSupp
  refine ⟨A*√V,by positivity,fun s L₀ hs hLs ε hε=>?_⟩
  obtain ⟨C,hC,hb⟩:=h (L₀/s) (div_pos hLs hs)
  have hE:Tendsto (fun E:ℝ=>E) (𝓝[>] (0:ℝ)) (𝓝 0):=nhdsWithin_le_nhds
  have hsmall:∀ᶠ E:ℝ in 𝓝[>] 0,E*s≤1:=
    ((hE.mul_const s).eventually (Iio_mem_nhds (by norm_num:0*s<1))).mono fun E hE=>hE.le
  have ht:Tendsto (fun E:ℝ=>A*√(V+C*√(2*(E*L₀)))) (𝓝[>] 0) (𝓝 (A*√V)):=by
    have h1:Tendsto (fun E:ℝ=>2*(E*L₀)) (𝓝[>] 0) (𝓝 0):=by simpa using (hE.mul_const L₀).const_mul 2
    simpa using ((h1.sqrt.const_mul C).const_add V).sqrt.const_mul A
  filter_upwards [self_mem_nhdsWithin,hsmall,ht.eventually (Iio_mem_nhds (by linarith: A*√V<A*√V+ε))] with E hpos hsmall hsmallC
  have hE':0<E:=hpos
  have h1:=hb s L₀ hs hLs rfl E (E*s) hE' (mul_pos hE' hs) hsmall (by simp)
  rw [div_self (mul_pos hE' hs).ne',Real.one_rpow,mul_one] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hsmallC.le (by positivity))
include hTranslate hSource hBoost in
theorem actualCenterOddBoost_coarse7 {R D:ℝ} (hR:0<R) (hD:0<D) (f:𝓢(Momentum,ℂ))
    (hSupp:∀ k:Momentum,f k≠0→‖k‖≤R):
    ∃ C₀:ℝ,0≤C₀∧∀ E s L₀:ℝ,0<E→0<s→0<L₀→E*L₀≤1→s≤D*L₀→
        ‖shellRead f (E*s) (S.moving (physicalPoint F (E*L₀) 0) (E*L₀) 1)‖≤
          C₀*(E*L₀)^(j+1)*(s/L₀)^((3:ℝ)/2):=by
  obtain ⟨A,V,hA,hV,h⟩:=actualCenterOddBoost_uniformPowers X F hTranslate hSource j hBoost hR hD f hSupp
  obtain ⟨C,hC,hb⟩:=h 1 zero_lt_one
  refine ⟨A*√(V+C*√2),by positivity,fun E s L₀ hE hs hLs hsmall hsl=>?_⟩
  have h:=hb L₀ L₀ hLs hLs (div_self hLs.ne') E (E*s) hE (mul_pos hE hs) hsmall (by nlinarith)
  have heq:(E*s)/(E*L₀)=s/L₀:=by field_simp;ring
  rw [heq] at h
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hA
  apply Real.sqrt_le_sqrt
  exact add_le_add_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hC) _
#print axioms XuGap.actualCenterOddBoost_refined5
#print axioms XuGap.actualCenterOddBoost_coarse7
end XuGap
