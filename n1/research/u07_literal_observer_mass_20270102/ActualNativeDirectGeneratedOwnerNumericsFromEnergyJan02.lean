import n1.research.u07_literal_observer_mass_20270102.ActualNativeDirectGeneratedOwnerNumericsJan02
import ActualOldReverseOwnerEnergyReentry432

/-! Actual coherent original owner energy into current literal
native likelihood hNum, with the proof-only offselected affine
extension. This removes aggregate hInner/hAnn/hReserve caller
premises, but not the genuine original local/annular physical
source premises. Source-only until original native coimport replay.
-/
namespace U07ActualNativeOwnerNumerics
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualGeneratedOwnerModulus851
  XuGap.ActualGeneratedOwnerData851 XuGap.ActualGeneratedAncillaryQueryCounts851
  XuGap.ActualSeedOwnerCardinality851 XuGap.NativeSchwartz XuGap.ActualInnerUnionReserve851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualSelectedEnergyRoster851
  XuGap.ActualEnergyOccurrence851 XuGap.ActualOwnerEnergyBinding851
  XuGap.ActualCompulsoryOwnerFinal851 XuGap.ActualOwnerEnergyExponential851
  XuGap.ActualOldReverseOwnerEnergyReentry432
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualAnnularOwnerReserve851 XuGap.ActualAnnularAffineReserve851
  XuGap.ActualNativeOwnerRawReserve851 XuGap.ActualOwnerNativeAnchorAffineBind851
  XuGap.ActualWeightedAnnularNative851 XuGap.ActualInnerOwnerRefinement851
open scoped BigOperators Matrix
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {Seed F B C K H Fr De Pr:Type}
 [Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K][Fintype H]
 [Fintype De][Fintype Pr][DecidableEq F][DecidableEq C]
variable {Patch Order TagA TagB Box Edge Face:Type*}
 [Fintype Patch][Fintype Order][Nonempty Order]
 [Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
 [Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G0:RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)
variable (U:Config n)(a:Site m→TagA)(b:Link m→TagB)

/-- Exact live current hNum from the original same-channel local
and annular energy inputs and original ancillary cost. Only the
selected affine entries must match the actual numerical current;
the unselected extension is used solely in the analytical donor.
The actual numerical current and mean are not altered. -/
def actualNativeDirectGeneratedOwnerNumericsFromEnergyJan02
    (sites:Seed→Finset (NativeSite m))(r:ℝ)(hr:0≤r)(hrOne:1≤r)
    (C0:originalFullSeedComponent851 sites r)
    (X:H→Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (fine:H→F→NativeSite m)(noise:H→B→NativeSite m)
    (coarse:H→C→NativeSite m)(compl:H→K→NativeSite m)
    (affF:H→F→Fin 2→Fin 3→ℝ)(affB:H→B→Fin 3→ℝ)
    (selF:H→F→Bool)(selB:H→B→Bool)(w:H→ℝ)
    (hw:∀ h,0≤w h)(hsum:∑h,w h=1)
    (c0 t A E V Dm Dg:ℝ)(hc:0≤c0)
    (hLocal:∀ h Cinner, Cinner∈actualInnerOwnersOfFull sites r C0→
      c0*t^2*((actualInnerSeeds sites r Cinner).card:ℝ)≤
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
        fine noise coarse A E V Dm Dg h≤c0*t^2*(nativeOwnerCount sites r C0:ℝ)/4):
    (cur mean:H→InputRow F B→ℝ)
    (hcur:∀ h p,physicalAffineSelected (selF h) (selB h) p=true →
      cur h p=weightedPhysicalAffine (w h) (affF h) (affB h) p)
    (frozen:Finset Fr)(fsite:Fr→NativeSite m)(sg:ℂ)
    (anchorsDe:De→Finset (NativeSite m))(anchorsPr:Pr→Finset (NativeSite m))
    (kindPr:Pr→OriginalShortMandatoryKind851)(detLog:De→ℂ)(profile:Pr→ℂ)
    (bRad Ninc:ℕ)(hb:500*r≤(bRad:ℝ))(hi:∀s,(sites s).card≤Ninc)
    (β:ℂ)(G P Bf Bd:ℝ)
    (hG:0≤G)(hP:0≤P)(hsg:‖sg⁻¹‖≤Real.exp G)
    (hdet:∀d∈generatedDetRows sites r C0 anchorsDe,(detLog d).re≤P)
    (hfactor:∀l∈generatedProfileRows sites r C0 kindPr anchorsPr,‖profile l‖≤1)
    (hF:((generatedFrozenRows sites r C0 frozen fsite).card:ℝ)≤Bf*(nativeOwnerCount sites r C0:ℝ))
    (hD:((generatedDetRows sites r C0 anchorsDe).card:ℝ)≤Bd*(nativeOwnerCount sites r C0:ℝ))
    (hAbsorb:G*Bf+P*Bd+((Fintype.card TagA:ℝ)+(Fintype.card TagB:ℝ))*
        ((5*(Ninc*(2*bRad+1)^4):ℕ):ℝ)≤β.re*(c0/2)*t^2/2):
    GeneratedOwnerNumerics sites r C0 fine noise coarse compl
      (fun h=>physicalAffineAnchor (fine h) (noise h))
      (fun h=>(X h).eval) w
      (fun h=>physicalAffineSelected (selF h) (selB h)) cur mean β
      frozen fsite sg anchorsDe actualOldNativeReverseLikelihoodAnchors432 anchorsPr kindPr detLog
      (actualOldNativeRawReverseLikelihoodKey432 G0 U a b) profile (c0/2) t := by
  have he:=actualOldReverseOwnerEnergyReentry432 sites r hr C0 X fine noise coarse compl
    affF affB selF selB w hw hsum c0 t A E V Dm Dg hc hLocal hA hE hV hcd hκ hcdc
    hFine hFT hFA hFE hBT hBA hBE hCoarse hCarry hMismatch hDefect hDelay
  dsimp only at he
  let size:ℝ:=nativeOwnerCount sites r C0
  let out:=outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0)
  have hAnn':-(c0*t^2*size/4)≤
      ∑h,(w h*rawOwnedEnergy out (fine h) (noise h) (coarse h) (compl h) (X h).eval+
        negativeAffine out (physicalAffineAnchor (fine h) (noise h))
          (physicalAffineSelected (selF h) (selB h)) (cur h)):=by
    calc
      _ ≤ ∑h,(w h*rawOwnedEnergy out (fine h) (noise h) (coarse h) (compl h) (X h).eval+
          negativeAffine out (physicalAffineAnchor (fine h) (noise h))
            (physicalAffineSelected (selF h) (selB h)) (weightedPhysicalAffine (w h) (affF h) (affB h))):=he.2.1
      _ = _ := by
        apply Finset.sum_congr rfl
        intro h _
        congr 1
        unfold negativeAffine
        apply Finset.sum_congr rfl
        intro p _
        by_cases hsel:physicalAffineSelected (selF h) (selB h) p=true
        · rw [hcur h p hsel]
        · have hs:physicalAffineSelected (selF h) (selB h) p=false:=Bool.eq_false_iff.mpr hsel
          simp [hs]
  exact actualNativeDirectGeneratedOwnerNumericsJan02 G0 U a b sites r hrOne C0 bRad Ninc hb hi
    fine noise coarse compl (fun h=>physicalAffineAnchor (fine h) (noise h))
    (fun h=>(X h).eval) w (fun h=>physicalAffineSelected (selF h) (selB h)) cur mean β
    frozen fsite sg anchorsDe anchorsPr kindPr detLog profile
    (c0/2) t (c0*t^2*size) (c0*t^2*size/4) G P Bf Bd
    he.1 hAnn' he.2.2 hG hP hsg hdet hfactor hF hD hAbsorb

end
end U07ActualNativeOwnerNumerics
