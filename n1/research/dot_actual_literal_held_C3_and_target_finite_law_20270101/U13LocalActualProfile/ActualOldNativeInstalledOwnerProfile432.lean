import ActualOldNativeInstalledOwnerLikelihoodPhysical432

/-! The exact original owner nonzero mandatory profile factors.
No global chosen-sector product is assumed. Fine/noise partition,
coverage, broad chart and regular Haar keys are literal original
sum labels; their true physical incident anchors are preserved. -/
noncomputable section
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open NativeSchwartz ActualSelectedEnergyRoster851 ActualGeneratedMandatorySplit851 ActualEnergyOccurrence851 ActualSixPhysicalRows851
open scoped BigOperators
variable {Y Seed F B C K A H Fr De Tag Pr:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
theorem actualOldNativeInstalledOwnerProfileNonzero432
    (sites:Seed→Finset Y)(r:ℝ)(o:originalFullSeedComponent851 sites r)
    (fine:H→F→Y)(noise:H→B→Y)(coarse:H→C→Y)(compl:H→K→Y)(affine:H→A→Y)
    (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)(β:ℂ)
    (frozen:Finset Fr)(fsite:Fr→Y)(sg:ℂ)
    (anchorsDe:De→Finset Y)(anchorsTag:Tag→Finset Y)(anchorsPr:Pr→Finset Y)(kindPr:Pr→OriginalShortMandatoryKind851)
    (detLog:De→ℂ)(likelihood:Tag→ℝ)(profile:Pr→ℂ)
    (hB:actualOldNativeInstalledOwnerFactor432 sites r o fine noise coarse compl affine D w selected cur mean β
      frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr detLog likelihood profile≠0):
    ∀l∈originalFullMandatoryQueries851 sites r kindPr anchorsPr o,profile l≠0:=by
  classical
  unfold actualOldNativeInstalledOwnerFactor432 at hB
  unfold physicalMandatoryKind physicalMandatoryAnchors physicalMandatoryValue at hB
  rw [actualMandatoryQueriesSum,actualMandatoryQueriesSum,actualMandatoryQueriesSum] at hB
  simp only [Finset.prod_disjSum,Sum.elim_inl,Sum.elim_inr] at hB
  intro l hl hz
  apply hB
  rw [Finset.prod_eq_zero hl hz]
  simp
end XuGap.ActualOldReverseRawTaggedPredictor432

namespace XuGap.ActualInnerOwnerRefinement851
open NativeSchwartz ActualGeneratedSeedGeometry851 ActualSeedOwnerCardinality851
variable {X Seed Label:Type}[PseudoMetricSpace X][Fintype X][Fintype Seed][Fintype Label]
theorem actualOldNativeInnerNearbyMandatory432 (sites:Seed→Finset X)(r:ℝ)(A:ActualInnerComponent sites r)
    (hr:0≤r)(C:originalFullSeedComponent851 sites r)
    (hA:A∈actualInnerOwnersOfFull sites r C)
    (x z:X)(hx:actualInnerMask sites r A x=true)
    (kind:Label→OriginalShortMandatoryKind851)(anchors:Label→Finset X)(l:Label)(hz:z∈anchors l)
    (hd:dist z x≤(kind l).radius*r-2*r):
    l∈originalFullMandatoryQueries851 sites r kind anchors C:=by
  classical
  obtain ⟨s,hs,y,hy,hxy⟩:=(actualInnerMaskMem sites r A x).mp hx
  have hs':s∈nativeOwnerSeeds sites r C:=by
    have hmem:s∈actualInnerSeeds sites r A:=by simp [actualInnerSeeds,hs]
    rw [←actualInnerFiberInFull sites r hr C A hA] at hmem
    exact (Finset.mem_filter.mp hmem).1
  apply (originalFullMandatoryQueryMem851 sites r kind anchors C l).mpr
  exact ⟨s,(nativeOwnerMembership sites r C s).mp hs',z,hz,y,hy,by
    linarith [dist_triangle z x y]⟩
end XuGap.ActualInnerOwnerRefinement851

namespace XuGap.ActualChosenSeedSector851
def smallProfile (χ:ℝ→ℝ)(a r:ℝ):ℝ:=χ ((r/a)^2)
def largeProfile (χ:ℝ→ℝ)(a r:ℝ):ℝ:=1-smallProfile χ a r
end XuGap.ActualChosenSeedSector851

namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
  ActualChosenSeedSector851 ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851 NativeSchwartz
abbrev ActualOldNativeOwnerProfileKey432 (F B:Type)(n:ℕ):=
  F ⊕ (B ⊕ (Site n ⊕ (Link n ⊕ Link n)))
def actualOldNativeOwnerProfileKind432 {F B:Type}{n:ℕ}:
    ActualOldNativeOwnerProfileKey432 F B n→OriginalShortMandatoryKind851
  | .inl _=>.finePlaquettePartition
  | .inr (.inl _)=>.coarseNoisePartition
  | .inr (.inr (.inl _))=>.coverageTest
  | .inr (.inr (.inr (.inl _)))=>.broadChart
  | .inr (.inr (.inr (.inr _)))=>.regularHaarRatio
def actualOldNativeOwnerHaarSincRatio432 (r:ℝ):ℝ:=
  if r=0 then 1 else (Real.sin r/r)^2
variable {F B C K:Type}[DecidableEq F][DecidableEq B]
variable {n m:ℕ}[NeZero n][NeZero m]
def actualOldNativeDetPhysicalAnchors432 (L:ℕ)(e:Link n):Finset (NativeSite m):=
  {nativeCenteredParent L e.1,nativeCenteredParent L (advance e.1 e.2)}
def actualOldNativeOwnerProfileValue432
    (X:XuGap.ActualPhysicalRowPriceBinding851.Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (χ rho:ℝ→ℝ)(δ W cchart:ℝ)
    (Sf:Finset F)(Sn:Finset B)(covered bad:Site n→Bool)(active:Link n→Bool)
    (rlink:Link n→ℝ):ActualOldNativeOwnerProfileKey432 F B n→ℂ
  | .inl p=>if p∈Sf then largeProfile χ (δ*X.t) (chord (X.fineGroup p))
      else smallProfile χ (δ*X.t) (chord (X.fineGroup p))
  | .inr (.inl b)=>if b∈Sn then largeProfile χ (W*X.t) (chord (X.noiseGroup b))
      else smallProfile χ (W*X.t) (chord (X.noiseGroup b))
  | .inr (.inr (.inl x))=>if covered x then 1 else if bad x then 0 else 1
  | .inr (.inr (.inr (.inl e)))=>if active e then smallProfile χ (cchart*X.t) (rlink e) else 1
  | .inr (.inr (.inr (.inr e)))=>if active e then
      rho (rlink e)*actualOldNativeOwnerHaarSincRatio432 (rlink e) else 1
def actualOldNativeOwnerProfileAnchors432
    (X:XuGap.ActualPhysicalRowPriceBinding851.Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (L:ℕ)(covered:Site n→Bool)(active:Link n→Bool):
    ActualOldNativeOwnerProfileKey432 F B n→Finset (NativeSite m)
  | .inl p=>physicalFineIncident X L p
  | .inr (.inl b)=>physicalNoiseIncident X b
  | .inr (.inr (.inl x))=>if covered x then ∅ else {nativeCenteredParent L x}
  | .inr (.inr (.inr (.inl e)))=>if active e then actualOldNativeDetPhysicalAnchors432 L e else ∅
  | .inr (.inr (.inr (.inr e)))=>if active e then actualOldNativeDetPhysicalAnchors432 L e else ∅
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeInstalledOwnerProfileNonzero432
#print axioms XuGap.ActualInnerOwnerRefinement851.actualOldNativeInnerNearbyMandatory432
