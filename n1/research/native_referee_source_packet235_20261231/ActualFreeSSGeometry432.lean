import ActualFreeMateResidues432
import ActualFreeSSRegistration432

/-! Exact geometry needed by the local SS witness. Pairwise
disjoint derivative shells alone do NOT imply absence of a
spectator flux if a plateau were also one near gp. The literal
standard base has the stronger support exclusion, which is
proved here before the radial local argument. -/
namespace ChargeCalibration
open GoT LatticeGap Filter Set Metric
noncomputable section

def SSGeometry (F:ActualFreeCalibration) : Prop :=
  Disjoint (tsupport F.base.f1) (tsupport F.pair.gp)

theorem standard_SS_geometry : SSGeometry standardFreeCalibration := by
  unfold SSGeometry standardFreeCalibration standardProfiles
  change Disjoint (tsupport (plateauBumpTest calibrationF1))
    (tsupport (normalizedBumpTest calibrationGP))
  rw [plateauBumpTest_support,normalizedBumpTest_support]
  exact center_gp_disjoint

/-- Being one near a closed support gives its inclusion in the
larger plateau support, not just disjoint derivatives. -/
theorem plateau_support_include (g f:Test)
    (h : ∃ U:Set GoT.E4,IsOpen U ∧ tsupport g⊆U ∧ ∀ x∈U,f x=1) :
    tsupport g⊆tsupport f := by
  obtain ⟨U,hU,hs,hf⟩:=h
  intro x hx
  apply subset_closure
  simp [hf x (hs hx)]

theorem local_SS_supports (F:ActualFreeCalibration) (H:SSGeometry F) :
    Disjoint (tsupport F.base.f) (tsupport F.pair.gp) ∧
    Disjoint (tsupport F.base.f2) (tsupport F.pair.gp) := by
  have hf := plateau_support_include _ _ F.base.outer
  have h2 := plateau_support_include _ _ F.base.middle
  exact ⟨H.mono_left hf,H.mono_left (h2.trans hf)⟩

/-- If f=1 on an open neighborhood of g's closed support, the
derivative of f has no point in that support, even after taking
the derivative's topological closure. -/
theorem derivative_avoids_plateau (g f:Test)
    (h : ∃ U:Set GoT.E4,IsOpen U ∧ tsupport g⊆U ∧ ∀ x∈U,f x=1) (μ:Fin 4) :
    Disjoint (tsupport (profile [μ] f)) (tsupport g) := by
  obtain ⟨U,hU,hs,hf⟩:=h
  have hD:tsupport (profile [μ] f)⊆Uᶜ := by
    apply closure_minimal _ hU.isClosed_compl
    intro z hz
    intro hzu
    have he : (f:GoT.E4→ℂ)=ᶠ[𝓝 z] fun _=>1 :=
      (hU.mem_nhds hzu).mono fun y hy=>hf y hy
    have hd := he.fderiv_eq (𝕜:=ℝ)
    apply hz
    rw [ordinary_profile_apply,hd,fderiv_const,ContinuousLinearMap.zero_apply]
  exact Set.disjoint_left.mpr fun z hz hg=>hD hz (hs hg)

theorem SS_active_plateaus (F:ActualFreeCalibration) (x:GoT.E4)
    (hx:x∈tsupport F.pair.g) :
    (F.base.f1:GoT.E4→ℂ)=ᶠ[𝓝 x] (fun _=>1) ∧
    (F.base.f:GoT.E4→ℂ)=ᶠ[𝓝 x] (fun _=>1) ∧
    (F.base.f2:GoT.E4→ℂ)=ᶠ[𝓝 x] (fun _=>1) := by
  rw [F.pair_g] at hx
  have h2:=plateau_support_include _ _ F.base.inner hx
  have hf:=plateau_support_include _ _ F.base.middle h2
  obtain ⟨U1,hU1,hs1,h1⟩:=F.base.outer
  obtain ⟨Uf,hUf,hsf,hf'⟩:=F.base.middle
  obtain ⟨U2,hU2,hs2,h2'⟩:=F.base.inner
  exact ⟨(hU1.mem_nhds (hs1 hf)).mono fun y hy=>h1 y hy,
    (hUf.mem_nhds (hsf h2)).mono fun y hy=>hf' y hy,
    (hU2.mem_nhds (hs2 hx)).mono fun y hy=>h2' y hy⟩

theorem SS_spectator_zero (F:ActualFreeCalibration) (H:SSGeometry F)
    (y:GoT.E4) (hy:y∈tsupport F.pair.gp) :
    (F.base.f1:GoT.E4→ℂ)=ᶠ[𝓝 y] (fun _=>0) ∧
    (F.base.f:GoT.E4→ℂ)=ᶠ[𝓝 y] (fun _=>0) ∧
    (F.base.f2:GoT.E4→ℂ)=ᶠ[𝓝 y] (fun _=>0) := by
  have hzero(g:Test)(h:Disjoint (tsupport g) (tsupport F.pair.gp)) :
      (g:GoT.E4→ℂ)=ᶠ[𝓝 y] fun _=>0 := by
    have hn:y∉tsupport g := fun hz=>Set.disjoint_left.mp h hz hy
    exact ((isClosed_tsupport g).isOpen_compl.mem_nhds hn).mono
      fun z hz=>by by_contra hne; exact hz (subset_closure hne)
  exact ⟨hzero _ H,hzero _ (local_SS_supports F H).1,hzero _ (local_SS_supports F H).2⟩

/-- Exterior current shells avoid the entire inner cutoff, so
the inner local residue may be evaluated with exterior z fixed.
The corresponding f2 shell is inside f's plateau. -/
theorem SS_shell_exclusions (F:ActualFreeCalibration) (ν μ:Fin 4) :
    Disjoint (tsupport (profile [ν] F.base.f1)) (tsupport F.base.f) ∧
    Disjoint (tsupport (profile [μ] F.base.f)) (tsupport F.base.f2) :=
  ⟨derivative_avoids_plateau _ _ F.base.outer ν,
    derivative_avoids_plateau _ _ F.base.middle μ⟩

end
end ChargeCalibration

#print axioms ChargeCalibration.standard_SS_geometry
#print axioms ChargeCalibration.SS_spectator_zero
#print axioms ChargeCalibration.SS_shell_exclusions

namespace ChargeCalibration
open GoT LatticeGap MeasureTheory Set Metric Filter
open scoped BigOperators
noncomputable section

/-- A physical smooth compact cutoff and an actual radial
cutoff define the SAME fixed-mate flux, whenever their values
agree in neighborhoods of both actual exterior endpoints.
No extension through the singular endpoints is used. -/
theorem actualMateFlux_cutoff (f g:Test) (hf:HasCompactSupport f)
    (hg:HasCompactSupport g) (xF xX:GoT.E4) (q:LowPlane) (α β:Fin 4)
    (hF:(f:GoT.E4→ℂ)=ᶠ[𝓝 xF] (g:GoT.E4→ℂ))
    (hX:(f:GoT.E4→ℂ)=ᶠ[𝓝 xX] (g:GoT.E4→ℂ))
    (hsf:∀ μ,tsupport (profile [μ] f)⊆physicalMateDomain xF xX)
    (hsg:∀ μ,tsupport (profile [μ] g)⊆physicalMateDomain xF xX) :
    localFlux f (physicalMateKernel xF xX q α β)=
      localFlux g (physicalMateKernel xF xX q α β) := by
  have hds:tsupport (f-g)⊆physicalMateDomain xF xX := by
    intro z hz
    constructor
    · intro h; subst z; exact support_difference_away f g xF hF hz
    · intro h; subst z; exact support_difference_away f g xX hX hz
  have hif (μ:Fin 4) : Integrable (fun z=>profile [μ] f z*
      physicalMateKernel xF xX q α β μ z) :=
    compact_product_integrable _ _ (hf.of_isClosed_subset isClosed_tsupport (ordinary_profile_support μ f))
      ((physicalMateKernel_smooth xF xX q α β μ).continuousOn.mono (hsf μ))
  have hig (μ:Fin 4) : Integrable (fun z=>profile [μ] g z*
      physicalMateKernel xF xX q α β μ z) :=
    compact_product_integrable _ _ (hg.of_isClosed_subset isClosed_tsupport (ordinary_profile_support μ g))
      ((physicalMateKernel_smooth xF xX q α β μ).continuousOn.mono (hsg μ))
  exact localFlux_cutoff_independent f g _ hif hig (hf.sub hg) _
    (isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl)
    hds (physicalMateKernel_smooth xF xX q α β)
    (fun z hz=>physicalMate_divergence xF xX z q α β hz)

end
end ChargeCalibration

#print axioms ChargeCalibration.actualMateFlux_cutoff

namespace ChargeCalibration
open GoT LatticeGap MeasureTheory Set Metric Filter
open scoped BigOperators
noncomputable section

/-- A compact actual cutoff with no included mate has exactly
zero flux by its own separated conservation. -/
theorem actualMate_none_cutoff (f:Test) (hf:HasCompactSupport f)
    (xF xX:GoT.E4) (q:LowPlane) (α β:Fin 4)
    (hF:xF∉tsupport f) (hX:xX∉tsupport f) :
    localFlux f (physicalMateKernel xF xX q α β)=0 := by
  have hds:tsupport f⊆physicalMateDomain xF xX := by
    intro z hz
    exact ⟨fun e=>hF (e ▸ hz),fun e=>hX (e ▸ hz)⟩
  exact localFlux_zero f _ hf _
    (isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl)
    hds (physicalMateKernel_smooth xF xX q α β)
    (fun z hz=>physicalMate_divergence xF xX z q α β hz)

/-- A plateau derivative excludes its center as a closed support. -/
theorem derivative_avoids_point_plateau (f:Test) (x:GoT.E4)
    (h:(f:GoT.E4→ℂ)=ᶠ[𝓝 x] (fun _=>1)) (μ:Fin 4) :
    x∉tsupport (profile [μ] f) := by
  obtain ⟨U,hU,hx,hf⟩:=eventually_nhds_iff.mp h
  have he : tsupport (profile [μ] f)⊆Uᶜ := by
    apply closure_minimal _ hU.isClosed_compl
    intro z hz hzu
    have hh : (f:GoT.E4→ℂ)=ᶠ[𝓝 z] fun _=>1 :=
      (hU.mem_nhds hzu).mono fun y hy=>hf y hy
    have hd:=hh.fderiv_eq (𝕜:=ℝ)
    apply hz
    rw [ordinary_profile_apply,hd,fderiv_const,ContinuousLinearMap.zero_apply]
  exact fun hz=>he hz hx

/-- Compare actual f to its literal shrinking cutoff without
requiring f to be radial or its derivative to be a sphere. -/
theorem actualMate_spin_cutoff (f:Test) (hf:HasCompactSupport f)
    (xF x:GoT.E4) (hxF:xF∉tsupport f)
    (hx:(f:GoT.E4→ℂ)=ᶠ[𝓝 x] (fun _=>1))
    (q:LowPlane) (α β:Fin 4) :
    localFlux f (physicalMateKernel xF x q α β)=
      ∑ p:Fin 6,qX α β p*exteriorCurv xF q p x := by
  have hxs : x∈tsupport f := by
    apply subset_closure
    simp [hx.self_of_nhds]
  have hne : xF≠x := fun e=>hxF (e.symm ▸ hxs)
  let r:=dist xF x/4
  have hr:0<r := by unfold r; exact div_pos (dist_pos.mpr hne) (by norm_num)
  have hgap:3*r<dist xF x := by unfold r; linarith [dist_pos.mpr hne]
  let g:=actualRadialCutoff x r hr
  have hg:HasCompactSupport g :=
    isCompact_closedBall.of_isClosed_subset isClosed_tsupport (radialCutoff_support x r hr)
  have hG : (g:GoT.E4→ℂ)=ᶠ[𝓝 x] (fun _=>1) :=
    (isOpen_ball.mem_nhds (mem_ball_self hr)).mono fun y hy=>actualRadialCutoff_plateau x r hr hy
  have hFg : (f:GoT.E4→ℂ)=ᶠ[𝓝 xF] (g:GoT.E4→ℂ) := by
    have gxF : xF∉tsupport g := fun h=>by
      have hh := radialCutoff_support x r hr h
      linarith [mem_closedBall.mp hh]
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hxF,
      (isClosed_tsupport g).isOpen_compl.mem_nhds gxF] with z h1 h2
    exact (image_eq_zero_of_notMem_tsupport h1).trans
      (image_eq_zero_of_notMem_tsupport h2).symm
  have hsf (μ:Fin 4):tsupport (profile [μ] f)⊆physicalMateDomain xF x := by
    intro z hz
    exact ⟨fun e=>hxF (ordinary_profile_support μ f (e ▸ hz)),
      fun e=>derivative_avoids_point_plateau f x hx μ (e ▸ hz)⟩
  have hsg (μ:Fin 4):tsupport (profile [μ] g)⊆physicalMateDomain xF x := by
    intro z hz
    have hh:=actualRadialDerivative_support x r hr μ hz
    exact ⟨fun e=>by subst z; linarith [mem_closedBall.mp hh.1],
      fun e=>by subst z; exact hh.2 (mem_ball_self hr)⟩
  rw [actualMateFlux_cutoff f g hf hg xF x q α β hFg (hx.trans hG.symm) hsf hsg]
  exact mate_spinor_flux_exact xF x hne r hr hgap q α β

/-- The same proof with curvature localized and a remote
spinor needs first center derivative (the exact qF action). -/
theorem actualMate_curv_cutoff (f:Test) (hf:HasCompactSupport f)
    (xX x:GoT.E4) (hxX:xX∉tsupport f)
    (hx:(f:GoT.E4→ℂ)=ᶠ[𝓝 x] (fun _=>1))
    (p:Fin 6) (α β:Fin 4) :
    localFlux f (physicalMateKernel x xX (lowPlaneAt p) α β)=
      ∑ μ:Fin 4,∑ a:Fin 4,qF α p μ a*
        spinorFirst (oldCoords (x-xX)) μ a β := by
  have hxs : x∈tsupport f := by
    apply subset_closure
    simp [hx.self_of_nhds]
  have hne : xX≠x := fun e=>hxX (e.symm ▸ hxs)
  let r:=dist xX x/4
  have hr:0<r := by unfold r; exact div_pos (dist_pos.mpr hne) (by norm_num)
  have hgap:3*r<dist xX x := by unfold r; linarith [dist_pos.mpr hne]
  let g:=actualRadialCutoff x r hr
  have hg:HasCompactSupport g :=
    isCompact_closedBall.of_isClosed_subset isClosed_tsupport (radialCutoff_support x r hr)
  have hG : (g:GoT.E4→ℂ)=ᶠ[𝓝 x] (fun _=>1) :=
    (isOpen_ball.mem_nhds (mem_ball_self hr)).mono fun y hy=>actualRadialCutoff_plateau x r hr hy
  have hXg : (f:GoT.E4→ℂ)=ᶠ[𝓝 xX] (g:GoT.E4→ℂ) := by
    have gxX : xX∉tsupport g := fun h=>by
      have hh := radialCutoff_support x r hr h
      linarith [mem_closedBall.mp hh]
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hxX,
      (isClosed_tsupport g).isOpen_compl.mem_nhds gxX] with z h1 h2
    exact (image_eq_zero_of_notMem_tsupport h1).trans
      (image_eq_zero_of_notMem_tsupport h2).symm
  have hsf (μ:Fin 4):tsupport (profile [μ] f)⊆physicalMateDomain x xX := by
    intro z hz
    exact ⟨fun e=>derivative_avoids_point_plateau f x hx μ (e ▸ hz),
      fun e=>hxX (ordinary_profile_support μ f (e ▸ hz))⟩
  have hsg (μ:Fin 4):tsupport (profile [μ] g)⊆physicalMateDomain x xX := by
    intro z hz
    have hh:=actualRadialDerivative_support x r hr μ hz
    exact ⟨fun e=>by subst z; exact hh.2 (mem_ball_self hr),
      fun e=>by subst z; linarith [mem_closedBall.mp hh.1]⟩
  rw [actualMateFlux_cutoff f g hf hg x xX (lowPlaneAt p) α β (hx.trans hG.symm) hXg hsf hsg]
  exact mate_curv_flux_exact xX x hne r hr hgap p α β

end
end ChargeCalibration

#print axioms ChargeCalibration.actualMate_none_cutoff
#print axioms ChargeCalibration.actualMate_spin_cutoff
#print axioms ChargeCalibration.actualMate_curv_cutoff
