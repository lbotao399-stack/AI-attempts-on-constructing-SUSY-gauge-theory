import ActualIntrinsicQueriedRegionOwnerJan02
import ActualIntrinsicCanonicalRegionFromKeepJan02

/-! Same measured priority coordinate on the canonical and
original actual full seed sets. For genuine corresponding
raw-owner region keys, original relative rank order and
region identity agree. The absolute selected count and
ordinal need not agree. This is the input to the actual
hybrid read/field endpoint replay, not an assumed equality
of the full canonical and original owner rosters. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.NativeSchwartz XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
  XuGap.ActualPhysicalRowPriceBinding851
open OriginalActualCompletePathMatrix948
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Y"=>NativeSite M.val
local notation "RawSeed"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕Y)
variable [LinearOrder RawSeed]
variable (X:Input (n:=N.val)(m:=M.val)(F:=RegisteredFace N.val)(B:=RegisteredBond M.val)
  (C:=RegisteredFace M.val)(K:=RegisteredComplement M.val))
variable (L:ℕ)(cutN:Paper.Lattice N)(b:ℕ)
local notation "possible"=>actualCorrectedPossibleSeedSitesJan02 X L (id:Y→Y)
local notation "sites" A=>fun s:↥A=>possible s.val
local notation "stencil" A=>fun s:↥A=>actualCorrectedPhysicalPadJan02 X L cutN b id s.val
local notation "Regions" A=>actualCorrectedOwnerRegionRosterJan02 (sites A) b
  (Finset.univ:Finset ↥A) (stencil A)
local notation "ownerFiber" A o=>actualIntrinsicFullOwnerFiberRawJan02 X L b A o.val
variable (u:RawSeed→ℝ)
local notation "rank" A=>actualCorrectedPhysicalPriorityOrderJan02 (sites A) b
  (Finset.univ:Finset ↥A) (stencil A) (fun s:↥A=>u s.val)
local notation "minSeed" A o=>actualCorrectedRegionPrioritySeedJan02 (sites A) b
  (Finset.univ:Finset ↥A) (stencil A) o
local notation "minRaw" A o=>(minSeed A o).val
variable (A A':Finset RawSeed)

/-- The priority fiber projected to raw physical labels is
exactly the literal actual mandatory owner raw key. -/
theorem actualIntrinsicActualRegionPriorityFiberEqJan02(o:Regions A):
    actualIntrinsicRegionPhysicalPriorityFiberJan02 (sites A) b
      (Finset.univ:Finset ↥A) (stencil A) Subtype.val o=ownerFiber A o:=rfl

theorem actualIntrinsicActualRegionMinRawReplayJan02(o:Regions A)(o':Regions A')
    (ho:ownerFiber A o=ownerFiber A' o'):
    minRaw A o=minRaw A' o':=by
  classical
  rw [actualIntrinsicRegionPriorityPhysicalSeedJan02 (sites A) b
    (Finset.univ:Finset ↥A) (stencil A) Subtype.val (fun _ _=>Iff.rfl) o,
    actualIntrinsicRegionPriorityPhysicalSeedJan02 (sites A') b
      (Finset.univ:Finset ↥A') (stencil A') Subtype.val (fun _ _=>Iff.rfl) o']
  have h:actualIntrinsicRegionPhysicalPriorityFiberJan02 (sites A) b
      (Finset.univ:Finset ↥A) (stencil A) Subtype.val o=
      actualIntrinsicRegionPhysicalPriorityFiberJan02 (sites A') b
      (Finset.univ:Finset ↥A') (stencil A') Subtype.val o':=ho
  rw [h]

/-- The true original region comparison in the selected
subtype is equivalent to comparing the same measured
continuous priority and fixed raw physical min label. -/
theorem actualIntrinsicActualRegionRankRawLtJan02(o p:Regions A):
    (rank A o).val<(rank A p).val↔
      u (minRaw A o)<u (minRaw A p)∨
        (u (minRaw A o)=u (minRaw A p)∧minRaw A o<minRaw A p):=by
  rw [actualIntrinsicPhysicalPriorityLtJan02 (sites A) b
    (Finset.univ:Finset ↥A) (stencil A) (fun x:↥A=>u x.val) o p]
  unfold actualCorrectedRegionPriorityEmbeddingJan02
  simp only [Prod.Lex.toLex_lt_toLex] <;> rfl

/-- True corresponding local physical owners have the same
relative original priority, despite deletion/reinsertion
of unrelated exterior regions between them. -/
theorem actualIntrinsicActualRegionRankRelativeReplayJan02
    (o p:Regions A)(o' p':Regions A')
    (ho:ownerFiber A o=ownerFiber A' o')
    (hp:ownerFiber A p=ownerFiber A' p'):
    (rank A o).val<(rank A p).val↔(rank A' o').val<(rank A' p').val:=by
  rw [actualIntrinsicActualRegionRankRawLtJan02 X L cutN b u A o p,
    actualIntrinsicActualRegionRankRawLtJan02 X L cutN b u A' o' p',
    actualIntrinsicActualRegionMinRawReplayJan02 X L cutN b A A' o o' ho,
    actualIntrinsicActualRegionMinRawReplayJan02 X L cutN b A A' p p' hp]

/-- Original raw minimum distinguishes the actual nonempty
region objects because the original selected representative
is injective on actual full-owner regions. -/
theorem actualIntrinsicActualRegionMinRawInjectiveJan02:
    Function.Injective (fun o:Regions A=>minRaw A o):=by
  intro o p h
  apply actualCorrectedRegionPrioritySeedInjectiveJan02 (sites A) b
    (Finset.univ:Finset ↥A) (stencil A)
  exact Subtype.ext h

theorem actualIntrinsicActualRegionRankIdentityReplayJan02
    (o p:Regions A)(o' p':Regions A')
    (ho:ownerFiber A o=ownerFiber A' o')
    (hp:ownerFiber A p=ownerFiber A' p'):
    rank A o=rank A p↔rank A' o'=rank A' p':=by
  have h1:=actualIntrinsicActualRegionMinRawReplayJan02 X L cutN b A A' o o' ho
  have h2:=actualIntrinsicActualRegionMinRawReplayJan02 X L cutN b A A' p p' hp
  constructor
  · intro h
    have he:o=p:=(rank A).injective h
    apply congrArg (rank A')
    apply actualIntrinsicActualRegionMinRawInjectiveJan02 X L cutN b A'
    exact h1.symm.trans ((congrArg (fun o:Regions A=>minRaw A o) he).trans h2)
  · intro h
    have he:o'=p':=(rank A').injective h
    apply congrArg (rank A)
    apply actualIntrinsicActualRegionMinRawInjectiveJan02 X L cutN b A
    exact h1.trans ((congrArg (fun o:Regions A'=>minRaw A' o) he).trans h2.symm)

/-- Exact pair of hypotheses used by actual old/new hybrid
read/field replay. No equality of absolute ranks. -/
theorem actualIntrinsicActualRegionHybridRankInputsJan02
    (o p:Regions A)(o' p':Regions A')
    (ho:ownerFiber A o=ownerFiber A' o')
    (hp:ownerFiber A p=ownerFiber A' p'):
    ((rank A o).val<(rank A p).val↔(rank A' o').val<(rank A' p').val)∧
    (rank A o=rank A p↔rank A' o'=rank A' p'):=
  ⟨actualIntrinsicActualRegionRankRelativeReplayJan02 X L cutN b u A A' o p o' p' ho hp,
    actualIntrinsicActualRegionRankIdentityReplayJan02 X L cutN b u A A' o p o' p' ho hp⟩

end
end Step17Source.Occupied.Marked
