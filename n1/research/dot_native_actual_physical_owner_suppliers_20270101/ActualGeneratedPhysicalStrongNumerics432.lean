import ActualOldReverseOwnerMagnitudeEnergyReentry432
import OriginalActualGeneratedOwnerData851

/-! Direct same actual physical Input X.eval, actual oriented owner anchors,
generated selected affine rule and real weighted affine coordinates.
The whole inner and weighted annular energy receipt produces the
GeneratedOwnerNumerics record, including the same strengthened magnitude
reserve. True ancillary profile/likelihood/det/frozen/cardinality/budget
inputs stay explicit, not arbitrary hInner/hAnn/hReserve/energy.
No historical signed table import needed here; actual shared T/Geo/Val
registration still required. Source-only pending native replay. -/
namespace XuGap.ActualOldReverseOwnerEnergyReentry432
open scoped BigOperators Matrix
open ActualPhysicalRowPriceBinding851 ActualSixPhysicalRows851
  ActualNativeCurvatureChord851 ActualAnnularOwnerReserve851
  ActualAnnularAffineReserve851 ActualNativeOwnerRawReserve851
  ActualOwnerEnergyBinding851 ActualOwnerNativeAnchorAffineBind851
  ActualCompulsoryOwnerFinal851 ActualWeightedAnnularNative851
  ActualInnerUnionReserve851 ActualInnerOwnerRefinement851
  ActualSeedOwnerCardinality851 NativeSchwartz ActualGeneratedSeedGeometry851
  ActualSelectedEnergyRoster851 ActualOwnerAllFlaggedMagnitude851
  ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {Seed F B C K H:Type}[Fintype Seed][Fintype F][Fintype B]
  [Fintype C][Fintype K][Fintype H][DecidableEq F][DecidableEq C]


variable {Fr De Tag Pr:Type}[Fintype De][Fintype Tag][Fintype Pr]
def actualGeneratedPhysicalStrongNumerics432
    (sites:Seed→Finset (NativeSite m))(r:ℝ)(hr:0≤r)
    (C0:originalFullSeedComponent851 sites r)
    (X:H→Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (fine:H→F→NativeSite m)(noise:H→B→NativeSite m)
    (coarse:H→C→NativeSite m)(compl:H→K→NativeSite m)
    (affF:H→F→Fin 2→Fin 3→ℝ)(affB:H→B→Fin 3→ℝ)
    (selF:H→F→Bool)(selB:H→B→Bool)(w:H→ℝ)
    (hw:∀ h,0≤w h)(hsum:∑h,w h=1)
    (c0 t A E V Dm Dg μ M:ℝ)(hc:0≤c0)(ht:0≤t)(hμ:0≤μ)
    (hSame:∀h,(X h).t=t)
    (hMag:∀h,M≤flaggedMagnitude (X h)
      (rawOwned (actualInnerUnionMask sites r C0) (coarse h)))
    (hLocal:∀ h Cinner, Cinner∈actualInnerOwnersOfFull sites r C0→
      c0*t^2*((actualInnerSeeds sites r Cinner).card:ℝ)+
      μ*t*flaggedMagnitude (X h) (rawOwned (actualInnerMask sites r Cinner) (coarse h))≤
        rawOwner (X h)
          (rawOwned (actualInnerMask sites r Cinner) (fine h))
          (rawOwned (actualInnerMask sites r Cinner) (noise h))
          (rawOwned (actualInnerMask sites r Cinner) (coarse h))
          (rawOwned (actualInnerMask sites r Cinner) (compl h)))
    (hA:0≤A)(hE:0≤E)(hV:0≤V)
    (hcd:∀ h,0≤(X h).cd)(hκ:∀ h,0≤(X h).κ)(hcdc:∀ h,0≤(X h).cdc)
    (hFine:∀ h p,outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0) (fine h p)=true→
      chord ((X h).fineGroup p)≤(X h).t ∧ (X h).eval.mask p=true)
    (hFT:∀ h p,outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0) (fine h p)=true→
      ∀ i a,|trueFineResidual (X h) p i a|≤A)
    (hFA:∀ h p,outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0) (fine h p)=true→
      ∀ i a,|affF h p i a|≤A)
    (hFE:∀ h p,outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0) (fine h p)=true→
      ∀ i a,|trueFineResidual (X h) p i a-affF h p i a|≤E)
    (hBT:∀ h b,outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0) (noise h b)=true→
      ∀ a,|trueNoiseResidual (X h) b a|≤A)
    (hBA:∀ h b,outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0) (noise h b)=true→
      ∀ a,|affB h b a|≤A)
    (hBE:∀ h b,outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0) (noise h b)=true→
      ∀ a,|trueNoiseResidual (X h) b a-affB h b a|≤E)
    (hCoarse:∀ h q,outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0) (coarse h q)=true→
      chord ((X h).coarseGroup q)≤(X h).tc)
    (hCarry:∀ h (q:CC C),|carry (X h).eval q|≤V)
    (hMismatch:∀ h q,outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0) (coarse h q)=true→
      ∀ i:Fin 2,∀ a:Fin 3,
        |((X h).eval.Mᵀ *ᵥ eAll (X h).eval) (q,i,a)-(X h).eval.coarse (q,i,a)|≤Dm)
    (hDefect:∀ h q,outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0) (coarse h q)=true→
      ∀ i:Fin 2,∀ a:Fin 3,∑ p:CC C,|defectMatrix (X h).eval (q,i,a) p|≤Dg)
    (hDelay:∀h,annularPhysicalLoss X
      (outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0))
        fine noise coarse A E V Dm Dg h≤c0*t^2*(nativeOwnerCount sites r C0:ℝ)/4)
    (hM:0≤M)(β:ℂ)(frozen:Finset Fr)(fsite:Fr→NativeSite m)(sg:ℂ)
    (anchorsDe:De→Finset (NativeSite m))(anchorsTag:Tag→Finset (NativeSite m))
    (anchorsPr:Pr→Finset (NativeSite m))(kindPr:Pr→OriginalShortMandatoryKind851)
    (detLog:De→ℂ)(likelihood:Tag→ℝ)(profile:Pr→ℂ)
    (mean:H→InputRow F B→ℝ)
    (Gc P H0 Bf Bd Bt:ℝ)(hGc:0≤Gc)(hP:0≤P)(hH:0≤H0)
    (hsg:‖sg⁻¹‖≤Real.exp Gc)
    (hdet:∀d∈generatedDetRows sites r C0 anchorsDe,(detLog d).re≤P)
    (hfactor:∀l∈generatedProfileRows sites r C0 kindPr anchorsPr,‖profile l‖≤1)
    (hl0:∀l∈generatedLikelihoodRows sites r C0 anchorsTag,0≤likelihood l)
    (hl:∀l∈generatedLikelihoodRows sites r C0 anchorsTag,likelihood l≤Real.exp H0)
    (hF:((generatedFrozenRows sites r C0 frozen fsite).card:ℝ)≤Bf*(nativeOwnerCount sites r C0:ℝ))
    (hD:((generatedDetRows sites r C0 anchorsDe).card:ℝ)≤Bd*(nativeOwnerCount sites r C0:ℝ))
    (hT:((generatedLikelihoodRows sites r C0 anchorsTag).card:ℝ)≤Bt*(nativeOwnerCount sites r C0:ℝ))
    (hAbsorb:Gc*Bf+P*Bd+H0*Bt≤β.re*(c0/2)*t^2/2):
    {num:GeneratedOwnerNumerics sites r C0 fine noise coarse compl
      (fun h=>physicalAffineAnchor (fine h) (noise h)) (fun h=>(X h).eval) w
      (fun h=>physicalAffineSelected (selF h) (selB h)) (fun h=>weightedPhysicalAffine (w h) (affF h) (affB h))
      mean β frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr detLog likelihood profile (c0/2) t //
      (c0/2)*t^2*(nativeOwnerCount sites r C0:ℝ)+μ*t*M≤num.E-num.L}:=by
  classical
  have hEnergy:=actualOldReverseOwnerMagnitudeEnergyReentry432 sites r hr C0 X fine noise coarse compl
    affF affB selF selB w hw hsum c0 t A E V Dm Dg μ M hc ht hμ hSame hMag hLocal
    hA hE hV hcd hκ hcdc hFine hFT hFA hFE hBT hBA hBE hCoarse hCarry hMismatch hDefect hDelay
  let En:ℝ:=c0*t^2*(nativeOwnerCount sites r C0:ℝ)+μ*t*M
  let Ln:ℝ:=c0*t^2*(nativeOwnerCount sites r C0:ℝ)/4
  have hStrong:(c0/2)*t^2*(nativeOwnerCount sites r C0:ℝ)+μ*t*M≤En-Ln:=hEnergy.2.2
  have hReserve:(c0/2)*t^2*(nativeOwnerCount sites r C0:ℝ)≤En-Ln:=
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hμ ht) hM)).trans hStrong
  exact ⟨{
    E:=En, L:=Ln, G:=Gc, P:=P, H0:=H0, Bf:=Bf, Bd:=Bd, Bt:=Bt,
    hInner:=hEnergy.1, hAnn:=hEnergy.2.1, hReserve:=hReserve,
    hG:=hGc, hP:=hP, hH:=hH, hsg:=hsg, hdet:=hdet, hfactor:=hfactor,
    hl0:=hl0, hl:=hl, hF:=hF, hD:=hD, hT:=hT, hAbsorb:=hAbsorb},hStrong⟩

end
end XuGap.ActualOldReverseOwnerEnergyReentry432
#print axioms XuGap.ActualOldReverseOwnerEnergyReentry432.actualGeneratedPhysicalStrongNumerics432
