import ActualRHSRepairClosureParentBoundJan02
import ActualIntrinsicFineRepairHardRawJan02

/-! Actual assigned incoming link -> original decoded owning
repair rectangle -> same nearby original seed -> compulsory
broad hard protector. Fixed delay 16H≤r; no arbitrary
cell diameter or independent hard factor. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.NativeSchwartz XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
  XuGap.ActualPhysicalRowPriceBinding851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable [LinearOrder (NativeSite M.val)]
variable (X:Input (n:=N.val)(m:=M.val)(F:=RegisteredFace N.val)
  (B:=RegisteredBond M.val)(C:=RegisteredFace M.val)(K:=RegisteredComplement M.val))
variable (L:ℕ)(hNM:N.val=L*M.val)(cut:Paper.Lattice N)(b:ℕ)
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
variable (Bad:Finset (NativeSite M.val))
local notation "Seed"=>actualChosenSeeds Sf Sn Bad
local notation "sites"=>generatedSeedSites X L id Sf Sn Bad

/-- The literal assigned link is in at least one actually
selected pad. Its own native parent is one of the complete
physical adjacency anchors in that same centered cut. -/
theorem actualIntrinsicAssignedParentNearSeedJan02(e:Link N.val)
    (he:e∈actualIntrinsicAssignedFromPadJan02 X L cut b Sf Sn Bad):
    ∃s:Seed,∃y∈sites s,dist (nativeCenteredParent (m:=M.val) L e.1) y≤(b:ℝ):=by
  classical
  unfold actualIntrinsicAssignedFromPadJan02 at he
  have he0:actualIntrinsicAssignmentStoredJan02 cut e∈
      actualCorrectedSelectedDeclaredUnionJan02 X L cut b id Sf Sn Bad:=
    (Finset.mem_filter.mp he).2
  unfold actualCorrectedSelectedDeclaredUnionJan02 at he0
  obtain ⟨s,_,hs⟩:=Finset.mem_biUnion.mp he0
  have hp:nativeCenteredParent (m:=M.val) L e.1∈
      actualMIDOwnerAdjacencyProjection432 L cut (actualIntrinsicAssignmentStoredJan02 cut e):=by
    unfold actualMIDOwnerAdjacencyProjection432
    refine Finset.mem_image.mpr ⟨siteEquiv N cut e.1,?_,by simp⟩
    unfold actualMIDOwnerAdjacencySite432
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,Or.inl (by
      simp [actualMidLinkEndSites432,actualIntrinsicAssignmentStoredJan02])⟩
  unfold actualCorrectedSelectedPadJan02 actualCorrectedPhysicalPadJan02 at hs
  obtain ⟨y,hy,hd⟩:=(Finset.mem_filter.mp hs).2 _ hp
  exact ⟨s,y,hy,hd⟩

/-- Geometry of the real decoded rectangle instruction.
Every active raw closure input of a declared incoming link
has a parent within b+16H of one of its actual selected seeds.
Use this SAME seed's original owner (joined by its actual
assignment query before graph). -/
variable (H C0:ℕ)
variable (χ:XuGap.ActualNativeFaceSelectorBall851.Site N.val→ℕ)
variable (rank:Finset ℕ→ℕ)
variable (hGeom:ActualOldRHSCellGeometryReceipt432 H C0 χ rank)

theorem actualIntrinsicAssignedRepairRawNearSeedJan02(e a:Link N.val)
    (he:e∈actualIntrinsicAssignedFromPadJan02 X L cut b Sf Sn Bad)
    (ha:a∈(actualOldRHSPhysicalCellComplex432 H C0 χ rank hGeom).closure
      ((actualOldRHSPhysicalCellComplex432 H C0 χ rank hGeom).owns e)):
    ∃s:Seed,∃y∈sites s,dist (nativeCenteredParent (m:=M.val) L a.1) y≤(b:ℝ)+16*H:=by
  obtain ⟨s,y,hy,hd⟩:=actualIntrinsicAssignedParentNearSeedJan02 X L cut b Sf Sn Bad e he
  have h:=actualRHSPhysicalOwnerClosureParentBoundJan02 H χ rank L hNM C0 hGeom e a ha
  rw [dist_comm] at h
  refine ⟨s,y,hy,?_⟩
  exact (dist_triangle _ _ _).trans (by
    push_cast at h
    linarith)

/-- Actual compulsory chart key at the true selected seed's
owner, without assuming all raw trace links are hard. For
b≤r and 16H≤r the threshold is ≤2r<304r. -/
theorem actualIntrinsicAssignedRepairRawBroadJan02
    (r:ℝ)(hr:0≤r)(hb:(b:ℝ)≤r)(hH:(16*H:ℝ)≤r)
    (covered:Site N.val→Bool)(active:Link N.val→Bool)
    (e a:Link N.val)
    (he:e∈actualIntrinsicAssignedFromPadJan02 X L cut b Sf Sn Bad)
    (ha:a∈(actualOldRHSPhysicalCellComplex432 H C0 χ rank hGeom).closure
      ((actualOldRHSPhysicalCellComplex432 H C0 χ rank hGeom).owns e))
    (hActive:active a=true):
    ∃s:Seed,actualIntrinsicBroadProfileKeyJan02
      (F:=RegisteredFace N.val)(B:=RegisteredBond M.val) a∈
      originalFullMandatoryQueries851 sites r
        actualOldOwnerProfileKind432 (actualOldOwnerProfileAnchors432 X L covered active)
        (originalFullSeedOwner851 sites r s):=by
  obtain ⟨s,y,hy,hd⟩:=actualIntrinsicAssignedRepairRawNearSeedJan02
    X L hNM cut b Sf Sn Bad H C0 χ rank hGeom e a he ha
  refine ⟨s,?_⟩
  exact actualIntrinsicMandatoryBroadNearJan02 X L r covered active sites
    (originalFullSeedOwner851 sites r s) a hActive s rfl y hy (by linarith)

end
end Step17Source.Occupied.Marked
