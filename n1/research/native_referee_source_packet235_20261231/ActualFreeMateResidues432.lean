import ActualFreeMateConservation432
import ActualFiniteRadialLimit432

/-! Actual mate-pattern residue classes for the free current.
The exterior curvature/fermion kernels are evaluated at their
literal separated positions. Finite coefficient limits are
summed before using the independently proved current conservation. -/
namespace ChargeCalibration
open GoT LatticeGap MeasureTheory Set Metric LinearJets.RadialGaussian
open ActualRadialIntegralLite432
open scoped BigOperators ContDiff Matrix
noncomputable section

theorem baseRadialDerivative_support (μ:Fin 4) :
    Function.support (baseRadialDerivative μ)⊆
      {u:GoT.E4 | 1/2<‖u‖ ∧ ‖u‖≤3} := by
  intro u hu
  have hn : deriv fluxChi ‖u‖≠0 := by
    intro h
    apply hu
    simp [baseRadialDerivative,h]
  exact fluxChi_deriv_support hn

/-- Actual angular coefficient times any fixed smooth off-zero
covariance is integrable on the fixed compact annulus. Near zero
the radial derivative vanishes identically. -/
theorem radialCoefficient_integrable (μ:Fin 4) (K:GoT.E4→ℂ)
    (hK:ContinuousOn K {u|u≠0}) :
    Integrable (fun u=>baseRadialDerivative μ u*K u) := by
  let B := closedBall (0:GoT.E4) 3 ∩ (ball (0:GoT.E4) (1/2))ᶜ
  have hB : IsCompact B := isCompact_closedBall.inter_right isOpen_ball.isClosed_compl
  have hs : Function.support (fun u=>baseRadialDerivative μ u*K u)⊆B := by
    intro u hu
    have h : baseRadialDerivative μ u≠0 := by intro hz; apply hu; simp [hz]
    have ⟨h1,h2⟩:=baseRadialDerivative_support μ h
    exact ⟨by simpa [mem_closedBall,dist_zero_right] using h2,
      by simp [mem_ball,dist_zero_right,not_lt.mpr h1.le]⟩
  have hB0 : B⊆{u:GoT.E4|u≠0} := by
    intro u hu he
    subst u
    exact hu.2 (mem_ball_self (by norm_num))
  have hderiv : Continuous (deriv fluxChi) := fluxChi_smooth.continuous_deriv (by simp)
  have hg : ContinuousOn (baseRadialDerivative μ) B := by
    unfold baseRadialDerivative
    apply Complex.ofRealCLM.continuous.continuousOn.comp
    exact (hderiv.comp continuous_norm).continuousOn.mul
      ((EuclideanSpace.proj (𝕜:=ℝ) (μ+1)).continuous.continuousOn.div
        continuous_norm.continuousOn (fun u hu=>norm_ne_zero_iff.mpr (hB0 hu)))
  exact (integrableOn_iff_integrable_of_support_subset hs).mp
    ((hg.mul (hK.mono hB0)).integrableOn_compact hB)

/-- These are the actual grouped spinor-local W_p and
curvature-local W_a of the preceding finite angular residue files. -/
theorem radialX_integrable (α β:Fin 4) (p:Fin 6) : Integrable (literalRadialX α β p) := by
  unfold literalRadialX
  apply integrable_finset_sum
  intro μ _
  apply integrable_finset_sum
  intro a _
  have hK : ContinuousOn (fun u:GoT.E4=>spinorKernel a β (oldCoords u)) {u|u≠0} :=
    (spinor_smooth a β).continuousOn.comp oldCoords_smooth.continuousOn
      (fun u hu=>fun e=>hu (oldCoords_injective (by simpa using e)))
  convert (radialCoefficient_integrable μ _ hK).const_mul
    ((gammaSpin (planeFirst p)*gammaSpin (planeSecond p)*gammaSpin μ) α a) using 1
  funext u
  ring

theorem radialF_integrable (p:Fin 6) (α a:Fin 4) :
    Integrable (fun u:GoT.E4=>literalRadialF p u α a) := by
  unfold literalRadialF
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply integrable_finset_sum
  intro μ _
  apply integrable_finset_sum
  intro t _
  have hK : ContinuousOn (fun u:GoT.E4=>
      curvatureKernel (planeFirst t) (planeSecond t) (planeFirst p) (planeSecond p)
        (oldCoords u)) {u|u≠0} :=
    (curvature_smooth _ _ _ _).continuousOn.comp oldCoords_smooth.continuousOn
      (fun u hu=>fun e=>hu (oldCoords_injective (by simpa using e)))
  exact (radialCoefficient_integrable μ _ hK).mul_const _

/-- Fixed rescaled coefficient support stays in radius3 exactly. -/
theorem radialX_support (α β:Fin 4) (p:Fin 6) :
    Function.support (literalRadialX α β p)⊆closedBall (0:GoT.E4) 3 := by
  intro u hu
  by_contra h
  have hD (μ:Fin 4):baseRadialDerivative μ u=0 := by
    by_contra hn
    exact h (mem_closedBall.mpr (by simpa [dist_zero_right] using (baseRadialDerivative_support μ hn).2))
  apply hu
  simp [literalRadialX,hD]

theorem radialF_support (p:Fin 6) (α a:Fin 4) :
    Function.support (fun u:GoT.E4=>literalRadialF p u α a)⊆closedBall (0:GoT.E4) 3 := by
  intro u hu
  by_contra h
  have hD (μ:Fin 4):baseRadialDerivative μ u=0 := by
    by_contra hn
    exact h (mem_closedBall.mpr (by simpa [dist_zero_right] using (baseRadialDerivative_support μ hn).2))
  apply hu
  simp [literalRadialF,hD]

/-- Weighted exterior coefficients are integrable when the
rescaled compact support avoids the remote endpoint. This is
the actual hypothesis used by finite local Taylor limits. -/
theorem remote_weight_integrable (W:GoT.E4→ℂ) (hW:Integrable W)
    (hs:Function.support W⊆closedBall (0:GoT.E4) 3)
    (F:GoT.E4→ℂ) (x y:GoT.E4) (r:ℝ) (hr:0<r)
    (hgap:3*r<dist x y) (hF:ContinuousOn F {z|z≠y}) :
    Integrable (fun u=>W u*F (x+r•u)) := by
  have hsep : MapsTo (fun u:GoT.E4=>x+r•u) (closedBall 0 3) {z|z≠y} := by
    intro u hu he
    have hdist : dist x y≤3*r := by
      rw [←he,dist_eq_norm,sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left (by simpa [mem_closedBall,dist_zero_right] using hu) hr.le |>.trans_eq (mul_comm _ _)
    exact (not_lt_of_ge hdist) hgap
  have hc : ContinuousOn (fun u=>F (x+r•u)) (closedBall (0:GoT.E4) 3) :=
    hF.comp (by fun_prop) hsep
  obtain ⟨C,hC⟩:=isCompact_closedBall.exists_bound_of_continuousOn hc
  have hbound : ∀ᵐ u:GoT.E4,‖W u*F (x+r•u)‖≤max C 0*‖W u‖ := by
    filter_upwards [] with u
    by_cases hu:W u=0
    · simp [hu]
    rw [norm_mul,mul_comm (max C 0)]
    exact mul_le_mul_of_nonneg_left ((hC u (hs hu)).trans (le_max_left _ _)) (norm_nonneg _)
  -- On compact support F is measurable; extend by indicator
  -- outside and multiply with W, which vanishes there.
  have hm : AEStronglyMeasurable (fun u=>W u*F (x+r•u)) := by
    have hme : AEStronglyMeasurable ((closedBall (0:GoT.E4) 3).indicator
      fun u=>F (x+r•u)) :=
      (hc.aestronglyMeasurable measurableSet_closedBall).indicator measurableSet_closedBall
    apply (hW.aestronglyMeasurable.mul hme).congr
    filter_upwards [] with u
    by_cases hu:W u=0
    · simp [hu]
    simp [Set.indicator_of_mem (hs hu)]
  exact ((hW.norm.const_mul (max C 0))).mono' hm hbound

end
end ChargeCalibration

#print axioms ChargeCalibration.radialCoefficient_integrable
#print axioms ChargeCalibration.remote_weight_integrable

namespace ChargeCalibration
open GoT LatticeGap MeasureTheory Set Metric LinearJets.RadialGaussian
open ActualRadialTaylorLite432
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators ContDiff Matrix
noncomputable section

def exteriorCurv (xF:GoT.E4) (q:LowPlane) (p:Fin 6) (z:GoT.E4) : ℂ :=
  curvatureKernel (planeFirst p) (planeSecond p) q.1.1 q.1.2 (oldCoords (z-xF))

def exteriorSpin (xX:GoT.E4) (a β:Fin 4) (z:GoT.E4):ℂ :=
  spinorKernel a β (oldCoords (z-xX))

theorem exteriorCurv_smooth (xF:GoT.E4) (q:LowPlane) (p:Fin 6) :
    ContDiffOn ℝ ∞ (exteriorCurv xF q p) {z|z≠xF} := by
  unfold exteriorCurv
  exact (curvature_smooth _ _ _ _).comp
    (oldCoords_smooth.comp (contDiff_id.sub contDiff_const)).contDiffOn
    (fun z hz=>fun e=>hz (sub_eq_zero.mp (oldCoords_injective (by simpa using e))))

theorem exteriorSpin_smooth (xX:GoT.E4) (a β:Fin 4) :
    ContDiffOn ℝ ∞ (exteriorSpin xX a β) {z|z≠xX} := by
  unfold exteriorSpin
  exact (spinor_smooth a β).comp
    (oldCoords_smooth.comp (contDiff_id.sub contDiff_const)).contDiffOn
    (fun z hz=>fun e=>hz (sub_eq_zero.mp (oldCoords_injective (by simpa using e))))

theorem radialMateTerm_integrable (xF xX x:GoT.E4) (r:ℝ) (hr:0<r)
    (hF:xF=x ∨ 2*r<dist xF x) (hX:xX=x ∨ 2*r<dist xX x)
    (q:LowPlane) (p:Fin 6) (a β α μ:Fin 4) :
    Integrable (fun z:GoT.E4=>profile [μ] (actualRadialCutoff x r hr) z*
      exteriorCurv xF q p z*exteriorSpin xX a β z*
      (gammaSpin (planeFirst p)*gammaSpin (planeSecond p)*gammaSpin μ) α a) := by
  let f:=profile [μ] (actualRadialCutoff x r hr)
  have hsup:=actualRadialDerivative_support x r hr μ
  have hc:HasCompactSupport f :=
    isCompact_closedBall.of_isClosed_subset isClosed_tsupport (hsup.trans inter_subset_left)
  have hs(y:GoT.E4)(hy:y=x ∨ 2*r<dist y x):tsupport f⊆{z|z≠y} := by
    intro z hz he
    subst y
    rcases hy with h|h
    · subst z; exact (hsup hz).2 (mem_ball_self hr)
    · exact (not_lt_of_ge (mem_closedBall.mp (hsup hz).1)) h
  have hK : ContinuousOn (fun z:GoT.E4=>
      exteriorCurv xF q p z*exteriorSpin xX a β z*
      (gammaSpin (planeFirst p)*gammaSpin (planeSecond p)*gammaSpin μ) α a) (tsupport f) :=
    (((exteriorCurv_smooth xF q p).continuousOn.mono (hs xF hF)).mul
      ((exteriorSpin_smooth xX a β).continuousOn.mono (hs xX hX))).mul continuousOn_const
  convert compact_product_integrable f _ hc hK using 1
  funext z
  ring

/-- Exact radial source regrouping for the one-local-spinor case.
Each scalar coefficient is rescaled, then the actual finite sum
is reassembled before using radius constancy. -/
theorem mate_spinor_radial_read (xF x:GoT.E4) (r:ℝ) (hr:0<r)
    (hgap:3*r<dist xF x) (q:LowPlane) (α β:Fin 4) :
    localFlux (actualRadialCutoff x r hr) (physicalMateKernel xF x q α β)=
      ∑ p:Fin 6,∫ u:GoT.E4,literalRadialX α β p u*exteriorCurv xF q p (x+r•u) := by
  have hg : 2*r<dist xF x := by linarith
  have hi := radialMateTerm_integrable xF x x r hr (Or.inr hg) (Or.inl rfl) q
  unfold localFlux physicalMateKernel oldMateKernel
  simp_rw [Finset.mul_sum,←oldCoords_sub]
  -- finite coefficientwise Fubini and the literal degree3
  -- rescaling; no independent radius assumption for each term.
  simp_rw [integral_finset_sum]
  simp_rw [show ∀ μ p a, (fun z:GoT.E4=>
    profile [μ] (actualRadialCutoff x r hr) z*
      ((gammaSpin (planeFirst p)*gammaSpin (planeSecond p)*gammaSpin μ) α a*
      curvatureKernel (planeFirst p) (planeSecond p) q.1.1 q.1.2 (oldCoords (z-xF))*
      spinorKernel a β (oldCoords (z-x)))) =
    (fun z=>profile [μ] (actualRadialCutoff x r hr) z*
      spinorKernel a β (oldCoords (z-x))*
      (((gammaSpin (planeFirst p)*gammaSpin (planeSecond p)*gammaSpin μ) α a)*
       exteriorCurv xF q p z)) from by
    intro μ p a; funext z; unfold exteriorCurv; ring]
  simp_rw [radialFluxScale x r hr _ _ _ 3 (physical_spinor_degree _ _)]
  simp only [div_self (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne')),one_mul]
  unfold literalRadialX
  simp_rw [Finset.sum_mul,integral_finset_sum]
  rw [Finset.sum_comm]
  simp [Finset.sum_comm,mul_assoc,mul_comm,mul_left_comm]

/-- The exact physical single-spinor residue, at the actual
exterior curvature point. No analytic approximation survives. -/
theorem mate_spinor_flux_exact (xF x:GoT.E4) (hxy:xF≠x) (r:ℝ) (hr:0<r)
    (hgap:3*r<dist xF x) (q:LowPlane) (α β:Fin 4) :
    localFlux (actualRadialCutoff x r hr) (physicalMateKernel xF x q α β)=
      ∑ p:Fin 6,qX α β p*exteriorCurv xF q p x := by
  let r0:=dist xF x/4
  have hr0:0<r0 := by unfold r0; positivity
  let V:=localFlux (actualRadialCutoff x r hr) (physicalMateKernel xF x q α β)
  have H (s:ℝ) (hs:0<s) (hs0:s<r0) :
      V=∑ p:Fin 6,∫ u:GoT.E4,literalRadialX α β p u*exteriorCurv xF q p (x+s•u) := by
    have hg : 3*s<dist xF x := by unfold r0 at hs0; linarith
    rw [show V=localFlux (actualRadialCutoff x s hs) (physicalMateKernel xF x q α β) from
      mate_radial_radius_independent xF x x r s hr hs
        (Or.inr (by rw [mul_max_of_nonneg _ _ (by norm_num)]; exact max_lt_iff.mpr ⟨by linarith,by linarith⟩))
        (Or.inl rfl) q α β]
    exact mate_spinor_radial_read xF x s hs hg q α β
  have h := finite_spinor_local_exact (I:=Fin 6) (x:=x)
    (exteriorCurv xF q) (fun p=>((exteriorCurv_smooth xF q p).contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds hxy.symm)).continuousAt)
    (literalRadialX α β) (radialX_integrable α β) 3 r0 (by norm_num) hr0
    (fun p u hu=>by simpa [mem_closedBall,dist_zero_right] using radialX_support α β p hu)
    (fun p s hs hs0=>remote_weight_integrable _ (radialX_integrable α β p)
      (radialX_support α β p) _ x xF s hs
      (by rw [dist_comm]; unfold r0 at hs0; linarith) (exteriorCurv_smooth xF q p).continuousOn)
    V H
  simp only [literalRadialX_integral] at h
  exact h

end
end ChargeCalibration

#print axioms ChargeCalibration.mate_spinor_flux_exact

namespace ChargeCalibration
open GoT LatticeGap MeasureTheory Set Metric LinearJets.RadialGaussian
open ActualRadialTaylorLite432
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators ContDiff Matrix
noncomputable section

theorem mate_curv_radial_read (xX x:GoT.E4) (r:ℝ) (hr:0<r)
    (hgap:3*r<dist xX x) (p:Fin 6) (α β:Fin 4) :
    localFlux (actualRadialCutoff x r hr) (physicalMateKernel x xX (lowPlaneAt p) α β)=
      (∑ a:Fin 4,∫ u:GoT.E4,literalRadialF p u α a*exteriorSpin xX a β (x+r•u))/(r:ℂ) := by
  have hg : 2*r<dist xX x := by linarith
  have hi := radialMateTerm_integrable x xX x r hr (Or.inl rfl) (Or.inr hg) (lowPlaneAt p)
  unfold localFlux physicalMateKernel oldMateKernel
  simp_rw [Finset.mul_sum,←oldCoords_sub]
  simp_rw [integral_finset_sum]
  simp_rw [show ∀ μ t a,(fun z:GoT.E4=>
    profile [μ] (actualRadialCutoff x r hr) z*
    ((gammaSpin (planeFirst t)*gammaSpin (planeSecond t)*gammaSpin μ) α a*
    curvatureKernel (planeFirst t) (planeSecond t) (lowPlaneAt p).1.1 (lowPlaneAt p).1.2
      (oldCoords (z-x))*spinorKernel a β (oldCoords (z-xX)))) =
    (fun z=>profile [μ] (actualRadialCutoff x r hr) z*
      curvatureKernel (planeFirst t) (planeSecond t) (planeFirst p) (planeSecond p)
        (oldCoords (z-x))*
      (((gammaSpin (planeFirst t)*gammaSpin (planeSecond t)*gammaSpin μ) α a)*
       exteriorSpin xX a β z)) from by intro μ t a;funext z;unfold exteriorSpin lowPlaneAt;ring]
  simp_rw [radialFluxScale x r hr _ _ _ 4 (physical_curvature_degree _ _ _ _)]
  have hpow : ((r:ℂ)^3/(r:ℂ)^4)=1/(r:ℂ) := by
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  simp only [hpow,one_div]
  unfold literalRadialF
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
  simp_rw [integral_finset_sum,div_eq_mul_inv,Finset.sum_mul]
  simp [Finset.sum_comm,mul_assoc,mul_comm,mul_left_comm]

theorem exteriorSpin_axis (xX x:GoT.E4) (h:x≠xX) (a β μ:Fin 4) :
    fderiv ℝ (exteriorSpin xX a β) x (EuclideanSpace.single (μ+1) 1)=
      spinorFirst (oldCoords (x-xX)) μ a β := by
  have hx : oldCoords (x-xX)≠0 := fun e=>h (sub_eq_zero.mp (oldCoords_injective (by simpa using e)))
  have hf := ((exteriorSpin_smooth xX a β).contDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds h)).differentiableAt (by simp)
  have hl : HasDerivAt (line x (μ+1)) (EuclideanSpace.single (μ+1) 1) 0 := by
    simpa only [line,one_smul,zero_add] using
      (hasDerivAt_const (0:ℝ) x).add
        ((hasDerivAt_id' (0:ℝ)).smul_const (EuclideanSpace.single (μ+1) (1:ℝ)))
  have he := hf.hasFDerivAt.comp_hasDerivAt (f:=line x (μ+1)) 0 hl
  rw [←spinor_first _ (normSq_pos _ hx).ne',partial_eq_oldLine _ _
    ((spinor_smooth a β).contDiffAt (nz_open.mem_nhds hx)).differentiableAt (by simp),←he.deriv]
  unfold exteriorSpin
  have hline (t:ℝ):oldCoords (line x (μ+1) t-xX)=oldLine (oldCoords (x-xX)) μ t := by
    funext ν
    simp [line,oldLine,oldCoords,Pi.single_apply,EuclideanSpace.single_apply]
    ring
  simp_rw [hline,line]

theorem exteriorSpin_D (xX x u:GoT.E4) (h:x≠xX) (a β:Fin 4) :
    fderiv ℝ (exteriorSpin xX a β) x u=
      ∑ μ:Fin 4,(u (μ+1):ℂ)*spinorFirst (oldCoords (x-xX)) μ a β := by
  have he:u=∑ μ:Fin 4,u (μ+1)•EuclideanSpace.single (μ+1) 1 := by
    ext j
    simp [EuclideanSpace.single_apply,PiLp.smul_apply,Finset.sum_ite_eq',Finset.mem_univ]
    rw [← Equiv.sum_comp (Equiv.addRight (1:Fin 4))]
    simp
  conv_lhs => rw [he]
  simp only [map_sum,map_smul,Complex.real_smul,exteriorSpin_axis xX x h]

theorem weighted_linear_integrable (W:GoT.E4→ℂ) (hW:Integrable W)
    (hs:Function.support W⊆closedBall (0:GoT.E4) 3)
    (D:GoT.E4→L[ℝ]ℂ) : Integrable (fun u=>W u*D u) := by
  apply (hW.norm.const_mul (3*‖D‖)).mono'
  · exact hW.aestronglyMeasurable.mul D.continuous.aestronglyMeasurable
  · filter_upwards [] with u
    by_cases h:W u=0
    · simp [h]
    have hu:‖u‖≤3 := by simpa [mem_closedBall,dist_zero_right] using hs h
    rw [norm_mul,mul_comm (3*‖D‖)]
    exact mul_le_mul_of_nonneg_left
      ((D.le_opNorm u).trans (by linarith [mul_le_mul_of_nonneg_left hu (norm_nonneg D)]))
      (norm_nonneg _)

/-- Actual exact curvature-local one-letter residue with remote
spinor mate. Dirac applies to the actual exterior covariance
derivative column; the literal qF action is the complete answer. -/
theorem mate_curv_flux_exact (xX x:GoT.E4) (hxy:xX≠x) (r:ℝ) (hr:0<r)
    (hgap:3*r<dist xX x) (p:Fin 6) (α β:Fin 4) :
    localFlux (actualRadialCutoff x r hr) (physicalMateKernel x xX (lowPlaneAt p) α β)=
      ∑ μ:Fin 4,∑ a:Fin 4,qF α p μ a*spinorFirst (oldCoords (x-xX)) μ a β := by
  let r0:=dist xX x/4
  have hr0:0<r0 := by unfold r0; positivity
  let V:=localFlux (actualRadialCutoff x r hr) (physicalMateKernel x xX (lowPlaneAt p) α β)
  let f (a:Fin 4):=exteriorSpin xX a β
  let D (a:Fin 4):=fderiv ℝ (f a) x
  have H (s:ℝ) (hs:0<s) (hs0:s<r0) :
      V=∑ a:Fin 4,(∫ u:GoT.E4,literalRadialF p u α a*f a (x+s•u))/(s:ℂ) := by
    have hg : 3*s<dist xX x := by unfold r0 at hs0; linarith
    rw [show V=localFlux (actualRadialCutoff x s hs) (physicalMateKernel x xX (lowPlaneAt p) α β) from
      mate_radial_radius_independent x xX x r s hr hs (Or.inl rfl)
        (Or.inr (by rw [mul_max_of_nonneg _ _ (by norm_num)]; exact max_lt_iff.mpr ⟨by linarith,by linarith⟩))
        (lowPlaneAt p) α β,
      mate_curv_radial_read xX x s hs hg]
    unfold f
    rw [Finset.sum_div]
  have hD (a:Fin 4):HasFDerivAt (f a) (D a) x :=
    ((exteriorSpin_smooth xX a β).contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds hxy.symm)).differentiableAt (by simp) |>.hasFDerivAt
  have h:=finite_curvature_local_exact (I:=Fin 4) f D hD
    (fun a u=>literalRadialF p u α a) (radialF_integrable p α) 3 r0 (by norm_num) hr0
    (fun a u hu=>by simpa [mem_closedBall,dist_zero_right] using radialF_support p α a hu)
    (literalRadialF_constant_zero p α)
    (fun a=>weighted_linear_integrable _ (radialF_integrable p α a) (radialF_support p α a) (D a))
    (fun a s hs hs0=>remote_weight_integrable _ (radialF_integrable p α a)
      (radialF_support p α a) _ x xX s hs
      (by rw [dist_comm]; unfold r0 at hs0; linarith) (exteriorSpin_smooth xX a β).continuousOn)
    V H
  let dX (μ:Fin 4):Dirac := fun a b=>spinorFirst (oldCoords (x-xX)) μ a b
  have he : ∑ a:Fin 4,∫ u:GoT.E4,literalRadialF p u α a*D a u =
      ∫ u:GoT.E4,literalRadialFTaylor p dX u α β := by
    rw [←integral_finset_sum _ (fun a _=>weighted_linear_integrable _
      (radialF_integrable p α a) (radialF_support p α a) (D a))]
    apply integral_congr_ae
    filter_upwards [] with u
    unfold D f dX literalRadialFTaylor
    simp_rw [exteriorSpin_D xX x u hxy.symm]
    simp [Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      Finset.mul_sum,mul_comm]
  rw [he,literalRadialFTaylor_integral] at h
  have hx : oldCoords (x-xX)≠0 := fun e=>hxy.symm (sub_eq_zero.mp (oldCoords_injective (by simpa using e)))
  rw [radialF_eq_qF p dX (spinor_Dirac_row _ hx)] at h
  exact h

end
end ChargeCalibration

#print axioms ChargeCalibration.mate_curv_flux_exact

namespace ChargeCalibration
open GoT LatticeGap MeasureTheory Set Metric LinearJets.RadialGaussian
open ActualRadialTaylorLite432
open scoped BigOperators

noncomputable section

def doubleMateCoefficient (q:LowPlane) (α β:Fin 4) : ℂ :=
  ∑ μ:Fin 4,∑ p:Fin 6,∑ a:Fin 4, ∫ u:GoT.E4,
    baseRadialDerivative μ u*
    curvatureKernel (planeFirst p) (planeSecond p) q.1.1 q.1.2 (oldCoords u)*
    spinorKernel a β (oldCoords u)*
    (gammaSpin (planeFirst p)*gammaSpin (planeSecond p)*gammaSpin μ) α a

theorem mate_double_radial_read (x:GoT.E4) (r:ℝ) (hr:0<r)
    (q:LowPlane) (α β:Fin 4) :
    localFlux (actualRadialCutoff x r hr) (physicalMateKernel x x q α β)=
      doubleMateCoefficient q α β/(r:ℂ)^4 := by
  have hi:=radialMateTerm_integrable x x x r hr (Or.inl rfl) (Or.inl rfl) q
  unfold localFlux physicalMateKernel oldMateKernel doubleMateCoefficient
  simp_rw [Finset.mul_sum,←oldCoords_sub,integral_finset_sum]
  simp_rw [show ∀ μ p a,(fun z:GoT.E4=>
    profile [μ] (actualRadialCutoff x r hr) z*
      ((gammaSpin (planeFirst p)*gammaSpin (planeSecond p)*gammaSpin μ) α a*
      curvatureKernel (planeFirst p) (planeSecond p) q.1.1 q.1.2 (oldCoords (z-x))*
      spinorKernel a β (oldCoords (z-x)))) =
    (fun z=>profile [μ] (actualRadialCutoff x r hr) z*
      (curvatureKernel (planeFirst p) (planeSecond p) q.1.1 q.1.2 (oldCoords (z-x))*
       spinorKernel a β (oldCoords (z-x)))*
      ((gammaSpin (planeFirst p)*gammaSpin (planeSecond p)*gammaSpin μ) α a)) from
      by intro μ p a;funext z;ring]
  simp_rw [radialFluxScale x r hr _ _ _ 7
    (singular_product (physical_curvature_degree _ _ _ _) (physical_spinor_degree _ _))]
  have hpow:((r:ℂ)^3/(r:ℂ)^7)=(1/(r:ℂ)^4) := by
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  simp_rw [hpow,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  simp [mul_assoc,mul_comm,mul_left_comm]

theorem mate_double_flux_zero (x:GoT.E4) (r:ℝ) (hr:0<r)
    (q:LowPlane) (α β:Fin 4) :
    localFlux (actualRadialCutoff x r hr) (physicalMateKernel x x q α β)=0 := by
  apply double_local_flux_zero (doubleMateCoefficient q α β) _ 1 (by norm_num)
  intro s hs hs0
  rw [mate_radial_radius_independent x x x r s hr hs
    (Or.inl rfl) (Or.inl rfl) q α β,mate_double_radial_read x s hs]

/-- The full finite no-local pattern is r³ times a product of
actual smooth remote covariances against a fixed radial test
coefficient. The two remote positions may coincide with each
other, but not with the active x. -/
abbrev MateIndex := Fin 4×Fin 6×Fin 4

def noLocalExterior (xF xX:GoT.E4) (q:LowPlane) (α β:Fin 4)
    (i:MateIndex) (z:GoT.E4):ℂ :=
  (gammaSpin (planeFirst i.2.1)*gammaSpin (planeSecond i.2.1)*gammaSpin i.1) α i.2.2 *
    exteriorCurv xF q i.2.1 z*exteriorSpin xX i.2.2 β z

theorem mate_none_radial_read (xF xX x:GoT.E4) (r:ℝ) (hr:0<r)
    (hF:3*r<dist xF x) (hX:3*r<dist xX x) (q:LowPlane) (α β:Fin 4) :
    localFlux (actualRadialCutoff x r hr) (physicalMateKernel xF xX q α β)=
      (r:ℂ)^3 * ∑ i:MateIndex,∫ u:GoT.E4,
        baseRadialDerivative i.1 u*noLocalExterior xF xX q α β i (x+r•u) := by
  have hi:=radialMateTerm_integrable xF xX x r hr
    (Or.inr (by linarith)) (Or.inr (by linarith)) q
  unfold localFlux physicalMateKernel oldMateKernel noLocalExterior
  simp_rw [Finset.mul_sum,integral_finset_sum,←oldCoords_sub]
  have he : ∀ μ p a, (fun z:GoT.E4=>profile [μ] (actualRadialCutoff x r hr) z*
    ((gammaSpin (planeFirst p)*gammaSpin (planeSecond p)*gammaSpin μ) α a*
     curvatureKernel (planeFirst p) (planeSecond p) q.1.1 q.1.2 (oldCoords (z-xF))*
     spinorKernel a β (oldCoords (z-xX)))) =
    (fun z=>profile [μ] (actualRadialCutoff x r hr) z*(fun _=>1) (z-x)*
      ((gammaSpin (planeFirst p)*gammaSpin (planeSecond p)*gammaSpin μ) α a*
       exteriorCurv xF q p z*exteriorSpin xX a β z)) := by
    intro μ p a
    funext z
    unfold exteriorCurv exteriorSpin
    simp
  simp_rw [he,radialFluxScale x r hr _ _ _ 0 singular_const,pow_zero,div_one,mul_one]
  simp [Fintype.sum_prod_type,←Finset.mul_sum]

theorem mate_none_flux_zero (xF xX x:GoT.E4) (hF:xF≠x) (hX:xX≠x)
    (r:ℝ) (hr:0<r) (hgF:3*r<dist xF x) (hgX:3*r<dist xX x)
    (q:LowPlane) (α β:Fin 4) :
    localFlux (actualRadialCutoff x r hr) (physicalMateKernel xF xX q α β)=0 := by
  let V:=localFlux (actualRadialCutoff x r hr) (physicalMateKernel xF xX q α β)
  let f:=noLocalExterior xF xX q α β
  have hf(i:MateIndex):ContinuousAt (f i) x :=
    (continuousAt_const.mul ((exteriorCurv_smooth xF q i.2.1).contDiffAt
       (isClosed_singleton.isOpen_compl.mem_nhds hF.symm)).continuousAt).mul
      ((exteriorSpin_smooth xX i.2.2 β).contDiffAt
       (isClosed_singleton.isOpen_compl.mem_nhds hX.symm)).continuousAt
  choose δ hδ hbound using fun i=>local_continuity_uniform (hf i) 3 1 (by norm_num) (by norm_num)
  let r0:=min (dist xF x/4) (dist xX x/4)
  have hr0:0<r0 := by unfold r0; positivity
  obtain ⟨s0,hs0,hsr,hsδ⟩:=finite_common_radius δ hδ r0 hr0
  let B := ∑ i:MateIndex,(‖f i x‖+1)*(∫ u:GoT.E4,‖baseRadialDerivative i.1 u‖)
  apply no_local_flux_zero V B s0 (by positivity) hs0
  intro s hs hs'
  have hg1:3*s<dist xF x := by unfold r0 at hsr; linarith [min_le_left (dist xF x/4) (dist xX x/4)]
  have hg2:3*s<dist xX x := by unfold r0 at hsr; linarith [min_le_right (dist xF x/4) (dist xX x/4)]
  rw [show V=localFlux (actualRadialCutoff x s hs) (physicalMateKernel xF xX q α β) from
    mate_radial_radius_independent xF xX x r s hr hs
      (Or.inr (by rw [mul_max_of_nonneg _ _ (by norm_num)]; exact max_lt_iff.mpr ⟨by linarith,by linarith⟩))
      (Or.inr (by rw [mul_max_of_nonneg _ _ (by norm_num)]; exact max_lt_iff.mpr ⟨by linarith,by linarith⟩))
      q α β,mate_none_radial_read xF xX x s hs hg1 hg2,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hs]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _=>?_ )
  have hi : Integrable (baseRadialDerivative i.1) := by
    simpa using radialCoefficient_integrable i.1 (fun _=>1) continuousOn_const
  apply (norm_integral_le_of_norm_le (hi.norm.const_mul (‖f i x‖+1)) ?_).trans_eq
    (integral_const_mul _ _)
  filter_upwards [] with u
  by_cases h:baseRadialDerivative i.1 u=0
  · simp [h]
  have hu:‖u‖≤3 := (baseRadialDerivative_support i.1 h).2
  have hest := hbound i s hs (hs'.trans (hsδ i)) u hu
  have ht : ‖f i (x+s•u)‖≤‖f i x‖+1 := by
    have h := norm_sub_norm_le (f i (x+s•u)) (f i x)
    linarith
  rw [norm_mul,mul_comm (‖f i x‖+1)]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

end
end ChargeCalibration

#print axioms ChargeCalibration.mate_double_flux_zero
#print axioms ChargeCalibration.mate_none_flux_zero
