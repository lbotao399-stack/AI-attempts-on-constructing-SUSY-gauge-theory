import ActualOldReverseLikelihoodRegisteredAnchor432
import OriginalActualGeneratedOwnerData851

/-! Actual original (11.5) selected owner bound with the
literal reverse physical likelihood role POPULATED.
This removes the independent numerical hl0/hl/hT caller
receipts for likelihood. All other actual corrected
physical energy/annulus/determinant/frozen/profile row
receipts are the original ones. No forward outer measure,
no new scalar/owner/seed normalization. Source-only. -/
namespace XuGap
open scoped BigOperators
open ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
  ActualGeneratedOwnerModulus851 ActualGeneratedOwnerData851
  ActualGeneratedAncillaryQueryCounts851 ActualSeedOwnerCardinality851
  NativeSchwartz ActualInnerUnionReserve851 ActualSixPhysicalRows851
  ActualSelectedEnergyRoster851 ActualEnergyOccurrence851 ActualOwnerEnergyBinding851
  ActualCompulsoryOwnerFinal851 ActualOwnerEnergyExponential851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {Seed F B C K A H Fr De Pr:Type}
  [Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
  [Fintype A][Fintype H][Fintype De][Fintype Pr][DecidableEq C]
variable {S:Type*}{TagA TagB Box:Type*}[Fintype TagA][Nonempty TagA]
  [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box]
variable (JN:ℕ)

/-- Actual required owner physical product with direct true
moving-U original likelihood population and its native
one-owner count. Actual hEnergy/hDet and original profile
receipts stay on the same complete selected source. -/
theorem actualOldReverseGeneratedOwnerBoundWithPhysicalLikelihood432
    (sites:Seed→Finset (NativeSite m))(r:ℝ)(hr:1≤r)
    (C0:originalFullSeedComponent851 sites r)(bRad Ninc:ℕ)(hb:500*r≤(bRad:ℝ))
    (hi:∀s,(sites s).card≤Ninc)
    (anchorsTag:ActualOldReverseLikelihoodKey432 m→Finset (NativeSite m))
    (hAnch:∀l,anchorsTag l⊆actualOldReverseLikelihoodAnchors432 l)
    (siteOK:S→Config n→ActualFiniteSU2OverlapU01.Site m→Prop)
    (eligible:S→Config n→ActualFiniteSU2OverlapU01.Site m→TagA→Prop)
    (bondOK:S→Config n→(ActualFiniteSU2OverlapU01.Site m→TagA)→Link m→Prop)
    (decode:Link m→(Fin JN→Box)→TagB)
    (x:S)(U:Config n)(a:ActualFiniteSU2OverlapU01.Site m→TagA)(b:Link m→TagB)
    (hne:∀p,¬siteOK x U p→∃i,eligible x U p i)
    (fine:H→F→NativeSite m)(noise:H→B→NativeSite m)
    (coarse:H→C→NativeSite m)(compl:H→K→NativeSite m)(affine:H→A→NativeSite m)
    (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)(β:ℂ)
    (frozen:Finset Fr)(fsite:Fr→NativeSite m)(sg:ℂ)
    (anchorsDe:De→Finset (NativeSite m))(anchorsPr:Pr→Finset (NativeSite m))
    (kindPr:Pr→OriginalShortMandatoryKind851)(detLog:De→ℂ)(profile:Pr→ℂ)
    (c t E Loss G P Bf Bd:ℝ)(hβ:0≤β.re)(hw:∀h,0≤w h)(hsum:∑h,w h=1)
    (hNoInner:∀h p,actualInnerUnionMask sites r C0 (affine h p)=true→selected h p=false)
    (hInner:∀h,E≤rawOwnedEnergy (actualInnerUnionMask sites r C0)
      (fine h) (noise h) (coarse h) (compl h) (D h))
    (hAnn:(-Loss)≤∑h,(w h*rawOwnedEnergy
      (outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0))
      (fine h) (noise h) (coarse h) (compl h) (D h)+
      negativeAffine (outerOwner (actualInnerUnionMask sites r C0) (nativeFullH200Mask sites r C0))
        (affine h) (selected h) (cur h)))
    (hReserve:c*t^2*(nativeOwnerCount sites r C0:ℝ)≤E-Loss)
    (hG:0≤G)(hP:0≤P)(hsg:‖sg⁻¹‖≤Real.exp G)
    (hdet:∀d∈generatedDetRows sites r C0 anchorsDe,(detLog d).re≤P)
    (hfactor:∀l∈generatedProfileRows sites r C0 kindPr anchorsPr,‖profile l‖≤1)
    (hF:((generatedFrozenRows sites r C0 frozen fsite).card:ℝ)≤
      Bf*(nativeOwnerCount sites r C0:ℝ))
    (hD:((generatedDetRows sites r C0 anchorsDe).card:ℝ)≤
      Bd*(nativeOwnerCount sites r C0:ℝ))
    (hAbsorb:G*Bf+P*Bd+
      ((Fintype.card TagA:ℝ)+(Fintype.card TagB:ℝ))*
        ((5*(Ninc*(2*bRad+1)^4):ℕ):ℝ)≤β.re*c*t^2/2):
    let likelihood:=actualOldReverseLikelihoodValue432 JN siteOK eligible bondOK decode x U a b
    ‖actualGeneratedOwnerProduct sites r C0 fine noise coarse compl affine D w selected cur mean β
        frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr detLog likelihood profile‖≤
      Real.exp (-β.re*c*t^2*(nativeOwnerCount sites r C0:ℝ)/2):=by
  intro likelihood
  let H0:ℝ:=(Fintype.card TagA:ℝ)+(Fintype.card TagB:ℝ)
  let Bt:ℝ:=((5*(Ninc*(2*bRad+1)^4):ℕ):ℝ)
  have hl0:∀l∈generatedLikelihoodRows sites r C0 anchorsTag,0≤likelihood l:=
    fun l _=>(actualOldReverseLikelihoodValue_bound432 JN siteOK eligible bondOK decode x U a b hne l).1
  have hl:∀l∈generatedLikelihoodRows sites r C0 anchorsTag,likelihood l≤Real.exp H0:=
    fun l _=>(actualOldReverseLikelihoodValue_bound432 JN siteOK eligible bondOK decode x U a b hne l).2
  have hT:((generatedLikelihoodRows sites r C0 anchorsTag).card:ℝ)≤
      Bt*(nativeOwnerCount sites r C0:ℝ):=by
    have he:=actualOldReverseLikelihoodRegisteredAnchorCount432 sites r hr C0
      bRad Ninc hb hi anchorsTag hAnch
    unfold Bt
    exact_mod_cast (by simpa [Nat.mul_assoc] using he :
      (generatedLikelihoodRows sites r C0 anchorsTag).card≤
        (5*(Ninc*(2*bRad+1)^4))*nativeOwnerCount sites r C0)
  exact actualGeneratedPhysicalOwnerBound sites r C0 fine noise coarse compl affine
    D w selected cur mean β frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr
    detLog likelihood profile c t E Loss G P H0 Bf Bd Bt (by linarith) hβ hw hsum
    hNoInner hInner hAnn hReserve hG hP (by positivity) hsg hdet hfactor hl0 hl hF hD hT hAbsorb

end
end XuGap
