import B7ActualOldGammaFullOwnerRoster432
import ActualOldSelectedPacketIncidentReentry432

/-! True actual Γ flag packet transport through the graph that already
contains a single required B vertex with every physical 500r owner
halo. A physical flagged face needs only one of its genuine incident
vertices in an actual Γ support read. Its real Bad singleton seed
forces that exact required B owner into Γ BEFORE any numerical pricing.
No use of the later output-only halo. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.NativeSchwartz XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualChosenSeedSector851
  XuGap.ActualOutputBadMagnitudeCoverage851 XuGap.ActualOwnerAllFlaggedMagnitude851
  XuGap.ActualInnerUnionReserve851 XuGap.ActualSeedOwnerCardinality851
open XuGap.ActualOrdinaryProjectedComponentWindow851
open OriginalActualCompletePathMatrix948
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Y" => NativeSite M.val
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
variable (X:Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=RegisteredComplement M.val))
variable (Sf:Finset F)(Sn:Finset B)(Bad:Finset Y)(hBad:Bad=actualOutputBadSites X)
variable (sites:actualChosenSeeds Sf Sn Bad→Finset Y)(r:ℝ)(hr:1≤r)
variable (hFlag:∀s:actualChosenSeeds Sf Sn Bad,∀x:Y,s.val=Sum.inr (Sum.inr x)→sites s={x})
variable (hShape:∀q,X.cx q=q.1 ∧ X.cμ q=orderedFaceAxis q.2 0 ∧ X.cν q=orderedFaceAxis q.2 1)
local notation "Owner" => originalFullSeedComponent851 sites r
local instance : DecidableEq Owner:=Classical.decEq _
variable {K Optional E:Type}[DecidableEq K][DecidableEq Optional][Fintype E][DecidableEq E]
variable (mult:E→ℕ)(Kset:Finset K)(O:Finset Optional)
local notation "Bset" => actualOldGlobalFullOwnerRoster432 sites r
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (read0:Key→ActualOrdinaryDecoratedRead N.val M.val)
local notation "Read" => actualOldGlobalOwnerDecoratedGraphRead432 sites r mult Kset O cutN read0
variable (c:ActualPhysicalComponent N M L cutN Bank Read)
local notation "OwnersΓ" => actualOldGammaFullOwners432 sites r mult Kset O L cutN read0 c

theorem actualOldGammaFlaggedFaceIncidentSelected432(q:C)
    (hq:X.tc<chord (X.coarseGroup q))(i:Key)(hi:i∈c.val)
    (x:Site M.val)(hx:x∈actualOldPhysicalRegisteredFaceIncident432 q)
    (hRead:toNativeSite x∈projectedDecoratedSupport N M L cutN (Read i)):
    ∃s:ActualOldLocalSelectedSeed432 sites r OwnersΓ,toNativeSite x∈sites s.val:=by
  classical
  obtain ⟨s,hs⟩:=actualOldFlaggedIncidentSeed432 X Sf Sn Bad hBad sites hFlag hShape q hq x hx
  let owner:Owner:=originalFullSeedOwner851 sites r s
  have ho:owner∈Bset:=Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩
  let Bowner: {o:Owner//o∈Bset}:=⟨owner,ho⟩
  have hxHalo:toNativeSite x∈originalFullSeedHalo851 sites r s:=by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,toNativeSite x,hs,by rw [dist_self]; positivity⟩
  have hxHull:toNativeSite x∈actualOldGlobalFullOwnerHull432 sites r owner:=
    (actualOldGlobalFullOwnerHull_mem432 sites r owner _).mpr ⟨s,rfl,hxHalo⟩
  have hTouch:=actualOldGammaTouchFullOwner432 sites r mult Kset O L cutN read0 Bowner i
    (toNativeSite x) hxHull hRead
  have hCi:actualPhysicalComponentOf N M L cutN Bank Read i=c:=by
    obtain ⟨u,hu⟩:=(actualSelectedGasComponentFamily_mem N M L cutN Bank Read c.val).mp c.property
    apply Subtype.ext
    exact (actualSelectedGasComponent_eq N M L cutN Bank Read _ _
      (SimpleGraph.Reachable.symm ((actualSelectedGasComponent_mem N M L cutN Bank Read u _).mp
        (hu ▸ hi)))).trans hu.symm
  have hown:owner∈OwnersΓ:=(actualOldGammaFullOwnerUnique432 sites r mult Kset O L cutN read0 c Bowner).mpr
    (hTouch.symm.trans hCi)
  exact ⟨⟨s,hown⟩,hs⟩

/-- Concrete packet allocator from the genuine original positive physical
face roster P and complete projected support of this selected original Γ.
A positive face need not have its lower corner in the occurrence read:
any true incident vertex suffices. -/
def actualOldGammaPhysicalPacket432(P:Finset C):Finset C:=by
  classical
  exact P.filter fun q=>∃i∈c.val,∃x∈actualOldPhysicalRegisteredFaceIncident432 q,
    toNativeSite x∈projectedDecoratedSupport N M L cutN (Read i)

theorem actualOldGammaPhysicalPacketMagnitudeEq432(P:Finset C):
    flaggedMagnitude X (actualOldSelectedPhysicalPacket432 sites r OwnersΓ
        (actualOldGammaPhysicalPacket432 sites r mult Kset O L cutN read0 c P))=
      flaggedMagnitude X (actualOldGammaPhysicalPacket432 sites r mult Kset O L cutN read0 c P):=by
  apply actualOldSelectedPacketIncidentMagnitudeEq432 X Sf Sn Bad hBad sites hFlag hShape r hr OwnersΓ
  intro q hq hf
  obtain ⟨i,hi,x,hx,hRead⟩:=(Finset.mem_filter.mp hq).2
  obtain ⟨s,hs⟩:=actualOldGammaFlaggedFaceIncidentSelected432 X Sf Sn Bad hBad sites r hr hFlag hShape
    mult Kset O L cutN read0 c q hf i hi x hx hRead
  exact ⟨s,x,hx,hs⟩
end
end Step17Source.Occupied.Marked
