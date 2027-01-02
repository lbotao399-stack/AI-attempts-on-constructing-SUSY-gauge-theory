import ActualIntrinsicPriorityRenumberReplayJan02
import ActualIntrinsicLocalSeedCompletionJan02
import ActualCorrectedPaddedStencilJan02
import ActualCorrectedOwnerBoundaryReplayJan02

/-! Connect the actual original H500 quotient component to
the raw finite owner key, then reconstruct the true declared
owner at the actual queried stored link. The original
Classical.choose declared witness is harmless: every pad
candidate shares the same actual physical projected anchor.
No absolute priority ordinal or global outside witness. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.NativeSchwartz XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualCorrectedOwnerBoundaryReplayJan02
open OriginalActualCompletePathMatrix948
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Y"=>NativeSite M.val
local notation "RawSeed"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕Y)
local notation "Stored"=>ActualMidStoredLink432 N
variable (X:Input (n:=N.val)(m:=M.val)(F:=RegisteredFace N.val)(B:=RegisteredBond M.val)
  (C:=RegisteredFace M.val)(K:=RegisteredComplement M.val))
variable (L:ℕ)(cutN:Paper.Lattice N)(b:ℕ)
local notation "possible"=>actualCorrectedPossibleSeedSitesJan02 X L (id:Y→Y)
local notation "adj"=>actualPotentialFullOwnerAdjJan02 possible (b:ℝ)
local notation "anchor" e=>actualMIDOwnerAdjacencyProjection432 (M:=M) L cutN e
variable (A:Finset RawSeed)
local notation "sites" A=>fun s:↥A=>possible s.val
local notation "owner" A=>originalFullSeedOwner851 (sites A) (b:ℝ)
local notation "Owner" A=>originalFullSeedComponent851 (sites A) (b:ℝ)
local instance : DecidableEq (Owner A):=Classical.decEq _

/-- Literal original potential seed set is nonempty for
every raw label: instantiate the original generated anchor
mem donor on the full typed universes. -/
theorem actualIntrinsicPossibleSeedNonemptyJan02(s:RawSeed):
    (possible s).Nonempty:=by
  classical
  let Sf:Finset (RegisteredFace N.val):=Finset.univ
  let Sn:Finset (RegisteredBond M.val):=Finset.univ
  let Bad:Finset Y:=Finset.univ
  have hs:s∈actualChosenSeeds Sf Sn Bad:=by
    rcases s with s|s|s <;> simp [actualChosenSeeds,Sf,Sn,Bad]
  let p:actualChosenSeeds Sf Sn Bad:=⟨s,hs⟩
  exact ⟨generatedSeedAnchor X L id Sf Sn Bad p,
    actualGeneratedSeedAnchorMem X L id Sf Sn Bad p⟩

def actualIntrinsicFullOwnerFiberRawJan02(c:Owner A):Finset RawSeed:=by
  classical
  exact (Finset.univ.filter (fun s:↥A=>owner A s=c)).image Subtype.val

/-- Exact actual original quotient owner is the raw
induced-graph reachability class. Uses the original
connectedComponentMk definition, not a model replacement. -/
theorem actualIntrinsicFullOwnerFiberRawExactJan02(s:↥A):
    actualIntrinsicFullOwnerFiberRawJan02 X L b A (owner A s)=
      actualOwnerRawKeysJan02 adj A s.val:=by
  classical
  ext t
  rw [actualOwnerRawKeysMemJan02]
  constructor
  · intro ht
    obtain ⟨u,hu,hval⟩:=Finset.mem_image.mp ht
    have he:owner A s=owner A u:=(Finset.mem_filter.mp hu).2.symm
    have hr:ActualOwnerReachJan02 adj A s.val u.val:=
      (actualPotentialOwnerReachEquivJan02 possible (b:ℝ) A s u).mp
        (SimpleGraph.ConnectedComponent.eq.mp he)
    exact hval ▸ hr
  · intro ht
    let u:↥A:=⟨t,actualOwnerReachSelectedJan02 ht⟩
    have he:owner A s=owner A u:=
      SimpleGraph.ConnectedComponent.eq.mpr
        ((actualPotentialOwnerReachEquivJan02 possible (b:ℝ) A s u).mpr ht)
    exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm⟩,rfl⟩

variable (Sf Sf':Finset (RegisteredFace N.val))(Sn Sn':Finset (RegisteredBond M.val))
variable (Bad Bad':Finset Y)
local notation "A0"=>actualChosenSeeds Sf Sn Bad
local notation "A1"=>actualChosenSeeds Sf' Sn' Bad'
local notation "stencil" A=>fun s:↥A=>actualCorrectedPhysicalPadJan02 X L cutN b id s.val
local notation "Changed" A=>actualOriginalMIDDeclaredStencilUnion432 (Finset.univ:Finset ↥A) (stencil A)
local notation "declared" A e=>actualCorrectedDeclaredSeedJan02 (Finset.univ:Finset ↥A) (stencil A) e
local notation "query" e=>actualCorrectedPadSeedQueryJan02 X L cutN b id e

/-- Literal stored-link query has either no selected pad or
its original complete physical owner raw set. -/
def actualIntrinsicStoredRegionOwnerRawJan02(A:Finset RawSeed)(e:Stored):Option (Finset RawSeed):=by
  classical
  exact if h:e∈Changed A then
    some (actualIntrinsicFullOwnerFiberRawJan02 X L b A (owner A (declared A ⟨e,h⟩)))
  else none

/-- The literal original regionOf lookup and the raw-owner
source are two views of the same chosen declared pad.
This converts a genuine physical rank lookup into the exact
full raw-owner key needed by the relative priority proof. -/
theorem actualIntrinsicStoredRegionOwnerRankJan02(A:Finset RawSeed)
    (order:actualCorrectedOwnerRegionRosterJan02 (sites A) b (Finset.univ:Finset ↥A) (stencil A)≃
      Fin (actualCorrectedOwnerRegionRosterJan02 (sites A) b (Finset.univ:Finset ↥A) (stencil A)).card)
    (e:Stored)(j:Fin (actualCorrectedOwnerRegionRosterJan02 (sites A) b (Finset.univ:Finset ↥A) (stencil A)).card)
    (h:actualCorrectedOwnerRegionOfJan02 (sites A) b (Finset.univ:Finset ↥A) (stencil A) order e=some j):
    actualIntrinsicStoredRegionOwnerRawJan02 X L cutN b A e=
      some (actualIntrinsicFullOwnerFiberRawJan02 X L b A (order.symm j).val):=by
  classical
  unfold actualCorrectedOwnerRegionOfJan02 at h
  by_cases he:e∈Changed A
  · rw [dif_pos he] at h
    have ho:order (actualCorrectedOwnerRegionAtJan02 (sites A) b
      (Finset.univ:Finset ↥A) (stencil A) ⟨e,he⟩)=j:=Option.some.inj h
    have hp:actualCorrectedOwnerRegionAtJan02 (sites A) b
      (Finset.univ:Finset ↥A) (stencil A) ⟨e,he⟩=order.symm j:=by
      rw [←ho,Equiv.symm_apply_apply]
    unfold actualIntrinsicStoredRegionOwnerRawJan02
    rw [dif_pos he]
    exact congrArg some (congrArg (actualIntrinsicFullOwnerFiberRawJan02 X L b A)
      (congrArg Subtype.val hp))
  · rw [dif_neg he] at h
    contradiction

/-- A selected possible pad candidate determines the TRUE
original owner of this stored link, independent of the
arbitrary declared-witness choice. This uses original
H500 shared-anchor equality, not equality of chosen seeds. -/
theorem actualIntrinsicStoredRegionOwnerFromCandidateJan02(e:Stored)(s:↥A0)
    (hs:s.val∈query e)(hn:(anchor e).Nonempty):
    actualIntrinsicStoredRegionOwnerRawJan02 X L cutN b A0 e=
      some (actualOwnerRawKeysJan02 adj A0 s.val):=by
  classical
  have hp:e∈stencil A0 s:=(Finset.mem_filter.mp hs).2
  have hm:e∈Changed A0:=Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,hp⟩
  unfold actualIntrinsicStoredRegionOwnerRawJan02
  rw [dif_pos hm]
  have hSame:owner A0 (declared A0 ⟨e,hm⟩)=owner A0 s:=
    actualCorrectedDeclaredOwnerSameJan02 L cutN (sites A0) b
      (Finset.univ:Finset ↥A0) (stencil A0)
      (fun p _ q hq=>actualCorrectedSelectedPadOwnerMarginJan02 X L cutN b id Sf Sn Bad p q hq)
      ⟨e,hm⟩ s (Finset.mem_univ _) hp hn
  rw [hSame,actualIntrinsicFullOwnerFiberRawExactJan02]

/-- Every actually queried stored-link owner replays on the
canonical sector once its true selected pad candidates and
the complete actual owner boundary query agree. Outside
positives outside those queries are unrestricted. -/
theorem actualIntrinsicQueriedStoredRegionOwnerReplayJan02(e:Stored)
    (hn:(anchor e).Nonempty)
    (hpad:∀s∈query e,s∈A0↔s∈A1)
    (hBoundary:∀s∈query e,s∈A0→
      ∀t∈actualOwnerBoundaryQueryJan02 adj (actualOwnerRawKeysJan02 adj A0 s),t∈A0↔t∈A1):
    actualIntrinsicStoredRegionOwnerRawJan02 X L cutN b A0 e=
      actualIntrinsicStoredRegionOwnerRawJan02 X L cutN b A1 e:=by
  classical
  by_cases he:e∈Changed A0
  · let s:↥A0:=declared A0 ⟨e,he⟩
    have hs:s.val∈query e:=Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(actualCorrectedDeclaredSeedSpecJan02
        (Finset.univ:Finset ↥A0) (stencil A0) ⟨e,he⟩).2⟩
    let s':↥A1:=⟨s.val,(hpad _ hs).mp s.property⟩
    rw [actualIntrinsicStoredRegionOwnerFromCandidateJan02 X L cutN b Sf Sn Bad e s hs hn,
      actualIntrinsicStoredRegionOwnerFromCandidateJan02 X L cutN b Sf' Sn' Bad' e s' hs hn]
    exact congrArg some (actualOwnerIntrinsicReplayJan02 adj A0 A1 s.val s.property
      (hBoundary _ hs s.property))
  · have he':e∉Changed A1:=by
      intro h
      apply he
      exact (actualCorrectedPadMembershipReadJan02 X L cutN b id Sf Sn Bad Sf' Sn' Bad' e hpad).mpr h
    simp [actualIntrinsicStoredRegionOwnerRawJan02,he,he']

end
end Step17Source.Occupied.Marked
