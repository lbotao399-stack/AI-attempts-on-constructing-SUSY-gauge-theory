import ActualFreeWickPattern432

/-! Actual fixed Wick mate pattern with curvature and spinor
external endpoints. This is the literal coefficient of an
inserted current after both of its letters have been paired.
Its full gamma/curvature sum is separately conserved, even when
the two exterior endpoints differ. -/
namespace ChargeCalibration
open GoT LatticeGap LatticeDag.FieldNodes MeasureTheory Set LinearJets.RadialGaussian
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix ContDiff
noncomputable section

def oldMateKernel (xF xX z : R4) (q : LowPlane) (α β μ:Fin 4) : ℂ :=
  ∑ p : Fin 6,∑ a : Fin 4,
    (gammaSpin (planeFirst p)*gammaSpin (planeSecond p)*gammaSpin μ) α a *
      curvatureKernel (planeFirst p) (planeSecond p) q.1.1 q.1.2 (z-xF)*
      spinorKernel a β (z-xX)

def oldMateDerivative (xF xX z:R4) (q:LowPlane) (α β:Fin 4) : ℂ :=
  ∑ μ:Fin 4,∑ p:Fin 6,∑ a:Fin 4,
    (gammaSpin (planeFirst p)*gammaSpin (planeSecond p)*gammaSpin μ) α a *
      (curvatureFirst (z-xF) μ (planeFirst p) (planeSecond p) q.1.1 q.1.2*
        spinorKernel a β (z-xX)+
       curvatureKernel (planeFirst p) (planeSecond p) q.1.1 q.1.2 (z-xF)*
        spinorFirst (z-xX) μ a β)

def mateDomain (xF xX:R4) : Set R4 := {z| z≠xF ∧ z≠xX}

theorem mateDomain_open (xF xX:R4) : IsOpen (mateDomain xF xX) := by
  exact isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl

theorem oldMateKernel_smooth (xF xX:R4) (q:LowPlane) (α β μ:Fin 4) :
    ContDiffOn ℝ ∞ (fun z=>oldMateKernel xF xX z q α β μ) (mateDomain xF xX) := by
  unfold oldMateKernel
  apply ContDiffOn.sum
  intro p _
  apply ContDiffOn.sum
  intro a _
  apply (contDiffOn_const.mul ?_).mul ?_
  · exact (curvature_smooth _ _ _ _).comp
      (contDiff_id.sub contDiff_const).contDiffOn (fun z hz=>sub_ne_zero.mpr hz.1)
  · exact (spinor_smooth _ _).comp
      (contDiff_id.sub contDiff_const).contDiffOn (fun z hz=>sub_ne_zero.mpr hz.2)

theorem oldMateDerivative_factor (xF xX z:R4) (q:LowPlane) (α β:Fin 4) :
    oldMateDerivative xF xX z q α β =
      (Sfirst (curvDerivativeColumn (z-xF) q)*
        (fun a b=>spinorKernel a b (z-xX))+
       Ssecond (curvColumn (z-xF) q) (fun μ a b=>spinorFirst (z-xX) μ a b)) α β := by
  unfold oldMateDerivative
  simp [Sfirst,Ssecond,gammaF,curvColumn,curvDerivativeColumn,Matrix.add_apply,
    Matrix.sum_apply,Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_four,Fin.sum_univ_succ,
    smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  ring

theorem oldMateDerivative_zero (xF xX z:R4) (q:LowPlane) (α β:Fin 4)
    (hz:z∈mateDomain xF xX) : oldMateDerivative xF xX z q α β=0 := by
  rw [oldMateDerivative_factor,S_two_exterior_column_zero _ _
    (sub_ne_zero.mpr hz.1) (sub_ne_zero.mpr hz.2)]
  rfl

theorem oldMate_physical_derivative (xF xX z:R4) (q:LowPlane) (α β:Fin 4)
    (hz:z∈mateDomain xF xX) :
    (∑ μ:Fin 4,partial μ (fun y=>oldMateKernel xF xX y q α β μ) z)=
      oldMateDerivative xF xX z q α β := by
  unfold oldMateKernel oldMateDerivative partial
  -- Actual shifted curvature and spinor covariances are smooth
  -- here, and derivatives of z−external are the original partial.
  simp_rw [fderiv_sum,fderiv_const_mul,fderiv_mul,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,smul_eq_mul,
    fderiv_comp_sub]
  simp_rw [←partial,curvature_first _ (normSq_pos _ (sub_ne_zero.mpr hz.1)).ne',
    spinor_first _ (normSq_pos _ (sub_ne_zero.mpr hz.2)).ne']
  ring

def physicalMateKernel (xF xX:GoT.E4) (q:LowPlane) (α β:Fin 4)
    (μ:Fin 4) (z:GoT.E4) : ℂ :=
  oldMateKernel (oldCoords xF) (oldCoords xX) (oldCoords z) q α β μ

def physicalMateDomain (xF xX:GoT.E4) : Set GoT.E4 := {z|z≠xF ∧ z≠xX}

theorem physicalMateKernel_smooth (xF xX:GoT.E4) (q:LowPlane) (α β μ:Fin 4) :
    ContDiffOn ℝ ∞ (physicalMateKernel xF xX q α β μ) (physicalMateDomain xF xX) := by
  unfold physicalMateKernel
  exact (oldMateKernel_smooth _ _ q α β μ).comp oldCoords_smooth.contDiffOn
    (fun z hz=>⟨fun h=>hz.1 (oldCoords_injective h),fun h=>hz.2 (oldCoords_injective h)⟩)

theorem physicalMate_divergence (xF xX z:GoT.E4) (q:LowPlane) (α β:Fin 4)
    (hz:z∈physicalMateDomain xF xX) :
    (∑ μ:Fin 4,fderiv ℝ (physicalMateKernel xF xX q α β μ) z
       (EuclideanSpace.single (μ+1) 1))=0 := by
  have ho : oldCoords z∈mateDomain (oldCoords xF) (oldCoords xX) :=
    ⟨fun h=>hz.1 (oldCoords_injective h),fun h=>hz.2 (oldCoords_injective h)⟩
  have hp (μ:Fin 4) :
      fderiv ℝ (physicalMateKernel xF xX q α β μ) z (EuclideanSpace.single (μ+1) 1)=
       partial μ (fun y=>oldMateKernel (oldCoords xF) (oldCoords xX) y q α β μ) (oldCoords z) := by
    have hs := physicalMateKernel_smooth xF xX q α β μ
    have hop : IsOpen (physicalMateDomain xF xX) :=
      isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl
    have hf := (hs.contDiffAt (hop.mem_nhds hz)).differentiableAt (by simp)
    have hl : HasDerivAt (line z (μ+1)) (EuclideanSpace.single (μ+1) 1) 0 := by
      simpa only [line,one_smul,zero_add] using
        (hasDerivAt_const (0:ℝ) z).add
          ((hasDerivAt_id' (0:ℝ)).smul_const (EuclideanSpace.single (μ+1) (1:ℝ)))
    have h := hf.hasFDerivAt.comp_hasDerivAt (f:=line z (μ+1)) 0 hl
    rw [partial_eq_oldLine (oldCoords z) μ
      (((oldMateKernel_smooth _ _ q α β μ).contDiffAt
        ((mateDomain_open _ _).mem_nhds ho)).differentiableAt (by simp)),←h.deriv]
    simp [physicalMateKernel,oldCoords_line,line]
  simp_rw [hp]
  rw [oldMate_physical_derivative _ _ _ _ _ _ ho,oldMateDerivative_zero _ _ _ _ _ _ ho]

end
end ChargeCalibration

#print axioms ChargeCalibration.oldMateDerivative_zero
#print axioms ChargeCalibration.physicalMate_divergence

namespace ChargeCalibration
open GoT LatticeGap MeasureTheory Set Metric Filter
open scoped BigOperators ContDiff
noncomputable section

theorem support_difference_away (f g:Test) (x:GoT.E4)
    (h : (f:GoT.E4→ℂ)=ᶠ[𝓝 x] (g:GoT.E4→ℂ)) :
    x∉tsupport (f-g) := by
  have he : (f-g:Test)=ᶠ[𝓝 x] (fun _ : GoT.E4=>0) := by
    filter_upwards [h] with y hy
    simp [SchwartzMap.sub_apply,hy]
  intro hx
  have hzero : ∀ᶠ y in 𝓝 x,(f-g) y=0 := he
  exact (mem_closure_iff_nhds.mp hx _ (hzero)) (by
    rintro ⟨y,hy,hne⟩
    exact hne hy)

theorem actualRadialDerivative_support (x:GoT.E4) (r:ℝ) (hr:0<r) (μ:Fin 4) :
    tsupport (profile [μ] (actualRadialCutoff x r hr))⊆
      closedBall x (2*r)∩(ball x r)ᶜ := by
  apply closure_minimal _ (isClosed_closedBall.inter isOpen_ball.isClosed_compl)
  intro z hz
  have hout := (ordinary_profile_support μ _ (subset_closure hz))
  refine ⟨radialCutoff_support x r hr hout,?_⟩
  intro hin
  have he : (actualRadialCutoff x r hr:GoT.E4→ℂ)=ᶠ[𝓝 z] fun _=>1 :=
    (isOpen_ball.mem_nhds hin).mono fun y hy=>actualRadialCutoff_plateau x r hr hy
  have hd := he.fderiv_eq (𝕜:=ℝ)
  apply hz
  rw [ordinary_profile_apply,hd,fderiv_const,ContinuousLinearMap.zero_apply]

/-- For either a genuinely local mate or a strictly remote mate,
the actual shrinking radial test derivative stays away from it.
This is independent for both exterior positions. -/
theorem actualRadialMate_integrable (xF xX x:GoT.E4) (r:ℝ) (hr:0<r)
    (hF:xF=x ∨ 2*r<dist xF x) (hX:xX=x ∨ 2*r<dist xX x)
    (q:LowPlane) (α β μ:Fin 4) :
    Integrable (fun z=>profile [μ] (actualRadialCutoff x r hr) z*
      physicalMateKernel xF xX q α β μ z) := by
  let f:=profile [μ] (actualRadialCutoff x r hr)
  have hsup:tsupport f⊆closedBall x (2*r)∩(ball x r)ᶜ :=
    actualRadialDerivative_support x r hr μ
  have hc:HasCompactSupport f :=
    isCompact_closedBall.of_isClosed_subset isClosed_tsupport (hsup.trans inter_subset_left)
  have hs:tsupport f⊆physicalMateDomain xF xX := by
    intro z hz
    have ⟨h1,h2⟩:=hsup hz
    have hne (y:GoT.E4) (hy:y=x ∨ 2*r<dist y x) : z≠y := by
      intro he; subst y
      rcases hy with h|h
      · subst z; exact h2 (mem_ball_self hr)
      · exact (not_lt_of_ge (mem_closedBall.mp h1)) h
    exact ⟨hne xF hF,hne xX hX⟩
  exact compact_product_integrable f _ hc
    (physicalMateKernel_smooth xF xX q α β μ).continuousOn.mono hs

/-- Two small radii are exactly equivalent for this fixed actual
mate pattern. Every singular endpoint has both cutoffs equal to
one locally; every remote endpoint has both identically zero
locally. The proof does not rely on a full Wick-sector sum. -/
theorem mate_radial_radius_independent (xF xX x:GoT.E4)
    (r s:ℝ) (hr:0<r) (hs:0<s)
    (hF:xF=x ∨ 2*max r s<dist xF x)
    (hX:xX=x ∨ 2*max r s<dist xX x)
    (q:LowPlane) (α β:Fin 4) :
    localFlux (actualRadialCutoff x r hr) (physicalMateKernel xF xX q α β)=
      localFlux (actualRadialCutoff x s hs) (physicalMateKernel xF xX q α β) := by
  let f:=actualRadialCutoff x r hr
  let g:=actualRadialCutoff x s hs
  have hf:HasCompactSupport f :=
    isCompact_closedBall.of_isClosed_subset isClosed_tsupport (radialCutoff_support x r hr)
  have hg:HasCompactSupport g :=
    isCompact_closedBall.of_isClosed_subset isClosed_tsupport (radialCutoff_support x s hs)
  have he (y:GoT.E4) (hy:y=x ∨ 2*max r s<dist y x) :
      (f:GoT.E4→ℂ)=ᶠ[𝓝 y] (g:GoT.E4→ℂ) := by
    rcases hy with h|h
    · subst y
      have h1 := (isOpen_ball.mem_nhds (mem_ball_self hr)).mono
        (fun z hz=>actualRadialCutoff_plateau x r hr hz)
      have h2 := (isOpen_ball.mem_nhds (mem_ball_self hs)).mono
        (fun z hz=>actualRadialCutoff_plateau x s hs hz)
      exact h1.trans h2.symm
    · have hr':2*r<dist y x := lt_of_le_of_lt (by linarith [le_max_left r s]) h
      have hs':2*s<dist y x := lt_of_le_of_lt (by linarith [le_max_right r s]) h
      have h1:∀ᶠ z in 𝓝 y,z∉closedBall x (2*r) :=
        isClosed_closedBall.isOpen_compl.mem_nhds (by simpa [mem_closedBall] using hr')
      have h2:∀ᶠ z in 𝓝 y,z∉closedBall x (2*s) :=
        isClosed_closedBall.isOpen_compl.mem_nhds (by simpa [mem_closedBall] using hs')
      filter_upwards [h1,h2] with z h1 h2
      have hz1:f z=0 := by by_contra hn; exact h1 (radialCutoff_support x r hr (subset_closure hn))
      have hz2:g z=0 := by by_contra hn; exact h2 (radialCutoff_support x s hs (subset_closure hn))
      rw [hz1,hz2]
  have hds:tsupport (f-g)⊆physicalMateDomain xF xX := by
    intro z hz
    constructor
    · intro h; subst z; exact support_difference_away f g xF (he xF hF) hz
    · intro h; subst z; exact support_difference_away f g xX (he xX hX) hz
  have bnd (t:ℝ) (ht:t≤max r s) (y:GoT.E4)
      (hy:y=x ∨ 2*max r s<dist y x):y=x ∨ 2*t<dist y x :=
    hy.imp_right fun hh=>lt_of_le_of_lt (by linarith) hh
  exact localFlux_cutoff_independent f g _
    (fun μ=>actualRadialMate_integrable xF xX x r hr (bnd r (le_max_left _ _) xF hF)
      (bnd r (le_max_left _ _) xX hX) q α β μ)
    (fun μ=>actualRadialMate_integrable xF xX x s hs (bnd s (le_max_right _ _) xF hF)
      (bnd s (le_max_right _ _) xX hX) q α β μ)
    (hf.sub hg) _ (isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl)
    hds (physicalMateKernel_smooth xF xX q α β)
    (fun z hz=>physicalMate_divergence xF xX z q α β hz)

end
end ChargeCalibration

#print axioms ChargeCalibration.actualRadialMate_integrable
#print axioms ChargeCalibration.mate_radial_radius_independent
