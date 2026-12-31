import ActualOldSignedFullInnerMagnitudeEnergy432
import ActualOldReverseHeldMovingInput432

/-! Actual moving signed input bank reentry. The coarse field
is the SAME held outer V in every Used trial, not Qraw or a
new repaired field. Thus physical owner magnitude/packet
are independent of trial coordinate z, with registered
face geometry and true signed chord read paid literally.
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualInnerUnionReserve851 XuGap.ActualInnerUnionMagnitude851
  XuGap.ActualOutputBadMagnitudeCoverage851 XuGap.ActualChosenSeedSector851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualOwnerEnergyBinding851 XuGap.ActualSeedOwnerCardinality851
  XuGap.ActualInnerOwnerRefinement851 XuGap.NativeSchwartz
open scoped BigOperators
variable {N M:ℕ+}{It:Type}[Fintype It][DecidableEq It]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val
local notation "Y" => NativeSite M.val
local notation "R" => ActualOldAllChannelInputRow432 N M
local notation "h0" => actualFirstIdentityChannel432
variable (A0:ActualOrdinaryHeldPhysicalCoordinates N It R)
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
variable (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
variable (V:Config M.val)(cutC:Paper.Lattice M)
variable (Qraw:(A0.used→ℝ)→Config M.val)(cut:ℕ)
local notation "X" => actualOldReverseHeldMovingInput432 A0 steps step row v V cutC Qraw cut
variable (z:A0.used→ℝ)
local notation "X0" => X z h0

/-- The physical held output V, threshold and registered face
geometry do not depend on the Used displacement. Hence Bad
and the physical owner/packet magnitude are exactly fixed. -/
theorem actualOldReverseHeldMovingMagnitudeFixed432
    (z':A0.used→ℝ)(P:Finset C):
    actualOutputBadSites X0=actualOutputBadSites (X z' h0) ∧
      ActualOwnerAllFlaggedMagnitude851.flaggedMagnitude X0 P=
        ActualOwnerAllFlaggedMagnitude851.flaggedMagnitude (X z' h0) P:=by
  exact ⟨rfl,rfl⟩

theorem actualOldReverseHeldMovingOwnerMagnitude432
    (Sf:Finset F)(Sn:Finset B)(Bad:Finset Y)
    (hBad:Bad=actualOutputBadSites X0)
    (sites:actualChosenSeeds Sf Sn Bad→Finset Y)
    (hFlag:∀s:actualChosenSeeds Sf Sn Bad,∀x:Y,
      s.val=Sum.inr (Sum.inr x)→sites s={x})
    (r:ℝ)(hr:1≤r)(O:originalFullSeedComponent851 sites r)(h:H):
    ownedFlaggedMagnitude (X z h) (actualInnerUnionMask sites r O)
      (fun f=>actualOldSignedCoarseAnchor432 cutC h f.1)=
    ownedFlaggedMagnitude X0 (actualInnerUnionMask sites r O)
      (fun f=>toNativeSite f.1):=by
  apply actualOldRegisteredInputSignedOwnerMagnitude432 X0 (X z h) Sf Sn Bad hBad
    sites hFlag (fun _=>⟨rfl,rfl,rfl⟩) (fun _=>⟨rfl,rfl,rfl⟩) r hr O cutC h rfl
  change actualOldOrdinarySignedNativeField432 M cutC V h=
    actualOldOrdinarySignedNativeField432 M cutC
      (actualOldOrdinarySignedNativeField432 M cutC V h0) h
  rw [actualOldOrdinarySignedNativeFieldIdentity432]

theorem actualOldReverseHeldMovingPhysicalPacket432
    (Sf:Finset F)(Sn:Finset B)(Bad:Finset Y)
    (hBad:Bad=actualOutputBadSites X0)
    (sites:actualChosenSeeds Sf Sn Bad→Finset Y)
    (hFlag:∀s:actualChosenSeeds Sf Sn Bad,∀x:Y,
      s.val=Sum.inr (Sum.inr x)→sites s={x})
    (r:ℝ)(hr:0≤r)(P:Finset C):
    letI:=Classical.decEq (originalFullSeedComponent851 sites r)
    ActualOwnerAllFlaggedMagnitude851.flaggedMagnitude X0 P≤
      ∑ owner∈Finset.univ.image (originalFullSeedOwner851 sites r),
        ownedFlaggedMagnitude X0 (actualInnerUnionMask sites r owner) (fun f=>toNativeSite f.1):=
  actualOldRegisteredPacketMagnitudeOwned432 X0 Sf Sn Bad hBad sites hFlag
    (fun _=>⟨rfl,rfl,rfl⟩) r hr P

end Step17Source.Occupied.Marked
