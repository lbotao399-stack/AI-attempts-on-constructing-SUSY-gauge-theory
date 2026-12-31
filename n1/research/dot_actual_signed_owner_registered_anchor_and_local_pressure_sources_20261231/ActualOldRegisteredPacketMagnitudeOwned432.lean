import ActualOldSignedNativeGroupFaceRead432
import OriginalActualAllFlaggedOwnerCoverage851

/-! True actual selected lower positive face packet magnitude is
a restriction of the identity physical coarse flagged bank.
One actual original typed owner per physical flagged face, through
its actual chosen Bad incident seed. Same all-H magnitude equality
uses the separate oriented-start map on every channel. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualInnerUnionReserve851 XuGap.ActualInnerUnionMagnitude851
  XuGap.ActualAllFlaggedOwnerCoverage851 XuGap.ActualOutputBadMagnitudeCoverage851
  XuGap.ActualOwnerAllFlaggedMagnitude851 XuGap.ActualChosenSeedSector851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851
  XuGap.NativeSchwartz
open scoped BigOperators
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite N.val):=nativeCoarseMetric N.val
variable {n:ℕ}[NeZero n]
variable {F B K:Type}[Fintype F][Fintype B][Fintype K][DecidableEq F][DecidableEq B]

theorem actualOldRegisteredPacketMagnitudeOwned432
    (X:Input (n:=n)(m:=N.val)(F:=F)(B:=B)(C:=RegisteredFace N.val)(K:=K))
    (Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite N.val))
    (hBad:Bad=actualOutputBadSites X)
    (sites:actualChosenSeeds Sf Sn Bad→Finset (NativeSite N.val))
    (hFlag:∀s:actualChosenSeeds Sf Sn Bad,∀x:NativeSite N.val,
      s.val=Sum.inr (Sum.inr x)→sites s={x})
    (hShape:∀q,X.cx q=q.1 ∧ X.cμ q=orderedFaceAxis q.2 0 ∧ X.cν q=orderedFaceAxis q.2 1)
    (r:ℝ)(hr:0≤r)(P:Finset (RegisteredFace N.val)):
    letI:=Classical.decEq (originalFullSeedComponent851 sites r)
    flaggedMagnitude X P≤∑ owner∈Finset.univ.image (originalFullSeedOwner851 sites r),
      ownedFlaggedMagnitude X (actualInnerUnionMask sites r owner) (fun f=>toNativeSite f.1):=by
  classical
  apply actualPacketMagnitudeOwned X sites r hr (fun f=>toNativeSite f.1) P
  intro f hf
  obtain ⟨s,hs⟩:=actualOutputFlagChosenCoverage X Sf Sn Bad hBad sites hFlag f hf
  exact ⟨s,by simpa [(hShape f).1] using hs⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRegisteredPacketMagnitudeOwned432
