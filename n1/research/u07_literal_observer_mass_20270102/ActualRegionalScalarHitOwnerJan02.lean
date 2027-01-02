import ActualIntrinsicQueriedRegionOwnerJan02

/-! Every actually hit region rank has a true selected pad witness
and that witness's original full H500 owner is the rank's exact
intrinsic raw key. No numeric support test and no arbitrary global
completion. The local component's existing selected Join receiver
then includes the whole owner. Source-only. -/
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
variable (A:Finset RawSeed)
local notation "possible"=>actualCorrectedPossibleSeedSitesJan02 X L (id:Y→Y)
local notation "sites"=>fun s:↥A=>possible s.val
local notation "owner"=>originalFullSeedOwner851 sites (b:ℝ)
local notation "stencil"=>fun s:↥A=>actualCorrectedPhysicalPadJan02 X L cutN b id s.val
local notation "Changed"=>actualOriginalMIDDeclaredStencilUnion432 (Finset.univ:Finset ↥A) stencil
local notation "Regions"=>actualCorrectedOwnerRegionRosterJan02 sites b (Finset.univ:Finset ↥A) stencil
variable (order:Regions≃Fin Regions.card)
local notation "regionOf"=>actualCorrectedOwnerRegionOfJan02 sites b (Finset.univ:Finset ↥A) stencil order
local notation "query" e=>actualCorrectedPadSeedQueryJan02 X L cutN b id e
local notation "fiber" o=>actualIntrinsicFullOwnerFiberRawJan02 X L b A o

theorem actualIntrinsicStoredRegionHitWitnessJan02(e:Stored)(j:Fin Regions.card)
    (h:regionOf e=some j):
    ∃s:↥A,s.val∈query e∧fiber (order.symm j).val=fiber (owner s):=by
  classical
  have he:e∈Changed:=by
    by_contra hn
    have hw:regionOf e=none:=
      (actualCorrectedOwnerRegionOfNoneJan02 sites b (Finset.univ:Finset ↥A) stencil order e).mpr hn
    rw [hw] at h
    contradiction
  let s:=actualCorrectedDeclaredSeedJan02 (Finset.univ:Finset ↥A) stencil ⟨e,he⟩
  have hpad:e∈stencil s:=
    (actualCorrectedDeclaredSeedSpecJan02 (Finset.univ:Finset ↥A) stencil ⟨e,he⟩).2
  have hraw:=actualIntrinsicStoredRegionOwnerRankJan02 X L cutN b A order e j h
  unfold actualIntrinsicStoredRegionOwnerRawJan02 at hraw
  rw [dif_pos he] at hraw
  refine ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpad⟩,?_⟩
  exact (Option.some.inj hraw).symm

/-- If a local graph owns every selected seed appearing in its
genuine region query, it owns the whole retained regional scalar
rank. The supplied closure is the original mandatory whole-owner
B rule, not an extra free membership test. -/
theorem actualIntrinsicStoredRegionHitOwnerSubsetJan02(e:Stored)(j:Fin Regions.card)
    (h:regionOf e=some j)(Blocal:Finset RawSeed)
    (hjoin:∀s:↥A,s.val∈query e→s.val∈Blocal)
    (hwhole:∀s:↥A,s.val∈Blocal→fiber (owner s)⊆Blocal):
    fiber (order.symm j).val⊆Blocal:=by
  obtain ⟨s,hs,he⟩:=actualIntrinsicStoredRegionHitWitnessJan02 X L cutN b A order e j h
  rw [he]
  exact hwhole s (hjoin s hs)

end
end Step17Source.Occupied.Marked
