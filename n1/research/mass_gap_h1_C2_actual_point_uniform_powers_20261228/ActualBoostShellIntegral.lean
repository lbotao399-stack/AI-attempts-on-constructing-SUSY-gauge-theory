import XuGap.ActualTimeBandUndo
import XuGap.BoostPatch
noncomputable section
open MeasureTheory Real Filter Topology Set
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} {τ θ R E₀:ℝ}
 (hτ:0<τ) (hsmall:τ≤1) (hθ:0<θ) (hR:0<R)
 (f:𝓢(Momentum,ℂ)) (hSupp:∀ k:Momentum,f k≠0→‖k‖≤R)
 (mixed:Momentum→Spatial→H→L[ℂ] H)
 (O:BoostOrbit τ mixed)
 (hCont:Continuous (Function.uncurry mixed)) (M:ℝ) (hM:∀ x y,‖mixed x y‖≤M)
 (T:(H→L[ℂ] H)→L[ℂ](H→L[ℂ] H))
 (B:Spatial→H→L[ℂ] H) (hB:Continuous B) (N:ℝ) (hN:∀ y,‖B y‖≤N)
 (hCov:∀ x y,T (mixed x y)=S.transport x (B y))
 (K₀:ℝ)
 (hBox:‖∫ y,boxKernel spatialKernel (boostWidths τ (R*θ)) 0 y • B y‖≤K₀)
include hτ hsmall hθ hR hSupp O hCont hM hB hN hCov hBox in
theorem actualBoostShell_of_box :
    ‖T (shellRead f θ (fun x=>mixed x 0))‖≤shellCost f*K₀:=by
  let w:=boostWidths τ (R*θ)
  let g:=boxKernel spatialKernel w 0
  have hw:∀ k,0<w k:=boost_widths_pos hτ (mul_pos hR hθ)
  have hg:Integrable g:=(boxKernel_integrable spatialKernel hw 0).1
  have he:=O.insert hτ hsmall hθ hR hSupp
  change shellRead f θ (fun x=>mixed x 0)=shellRead f θ (fun x=>∫ y,g y • mixed x y) at he
  have hi (x:Momentum):Integrable (fun y:Spatial=>g y • mixed x y):=
    spatial_smear_integrable hg (hCont.comp (continuous_const.prodMk continuous_id)) (hM x)
  have hiOuter:Integrable (fun x:Momentum=>inverseKernel f x •
      ∫ y,g y • mixed (shellShift θ x) y):=by
    refine ((inverseKernel f).integrable.norm.mul_const ((∫ y,‖g y‖)*M)).mono' ?_ ?_
    · have hcont:Continuous (fun x:Momentum=>∫ y,g y • mixed (shellShift θ x) y):=by
        apply continuous_iff_continuousAt.mpr
        intro x
        apply tendsto_integral_filter_of_dominated_convergence (fun y=>‖g y‖*M)
        · exact Eventually.of_forall fun z=>(hi (shellShift θ z)).aestronglyMeasurable
        · exact Eventually.of_forall fun z=>Eventually.of_forall fun y=>(norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left (hM _ _) (norm_nonneg _))
        · exact hg.norm.mul_const _
        · exact Eventually.of_forall fun y=>
            ((hCont.comp ((shellShift_cont θ).prodMk continuous_const)).const_smul _).tendsto x
      exact ((inverseKernel f).continuous.smul hcont).aestronglyMeasurable
    · filter_upwards with x
      rw [norm_smul ((inverseKernel f) x) (∫ y,g y • mixed (shellShift θ x) y)]
      exact mul_le_mul_of_nonneg_left (convolution_L1 volume _ hg (hM _)) (norm_nonneg _)
  rw [he]
  unfold shellRead
  rw [←T.integral_comp_comm hiOuter]
  simp_rw [map_smul]
  apply convolution_L1 volume _ (inverseKernel f).integrable
  intro x
  rw [←T.integral_comp_comm (hi (shellShift θ x))]
  simp_rw [map_smul,hCov,←map_smul]
  have hI:Integrable (fun y:Spatial=>g y • B y):=spatial_smear_integrable hg hB hN
  rw [(S.transport (shellShift θ x)).integral_comp_comm hI]
  exact (S.transport_bound _ _).trans hBox
#print axioms XuGap.actualBoostShell_of_box
end XuGap
