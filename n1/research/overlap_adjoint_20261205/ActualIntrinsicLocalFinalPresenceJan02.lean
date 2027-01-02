import ActualIntrinsicLocalBranchRegistryJan02
import ActualIntrinsicStaticLeafDecodeJan02
import ActualIntrinsicLocalPriorPacketJan02
import ActualOldFinalOutputFlagPredicateRead432

/-! Original intrinsic local final presence test from the
actual reconstructed native final branch record. The local
finite bank, target support and actual complete read/Raw/
Held/Z registries are checked exactly, not a numerical
nonzero condition or witness of global admission. Source
candidate; actual primitive producer supplies the record. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{E K Ticket Seed I Chart:Type}
 [Fintype E][DecidableEq E][DecidableEq K][DecidableEq Ticket][Fintype Seed]
 [Fintype I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "NS"=>Slot M.val
local notation "Read"=>OldPhysicalRead (N:=N)(M:=M)
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder NS][LinearOrder (SignedSlot NS)][DecidableEq NS]
variable (D SLog:ActualHeldPathFamily Chart NS NS)
local notation "DP"=>D.shape
local notation "SP"=>SLog.shape
local instance : Fintype (ActualPostGraphKey DP):=by
  letI:∀i j:NS,Fintype (DP.Path i j):=DP.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SP):=by
  letI:∀i:NS,Fintype (SP.Path i i):=fun i=>SP.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey DP):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SP):=Classical.decEq _
variable (mult:ActualStageExponentKey DP SP E→ℕ)
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "Owner"=>originalFullSeedComponent851 sites r
local instance : DecidableEq Owner:=Classical.decEq _
variable (Bset:Finset Owner)(Kset:Finset K)(O:Finset Ticket)
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
local notation "Key"=>ActualSelectedGasKey Bank
variable (keys:List Key)
variable (R:ActualIntrinsicLocalBranchRecordJan02 (I:=I) D SLog mult sites r Bset Kset O keys)
variable (w:Windows I (Link N.val×Fin 3))
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (X:Finset (NativeSite M.val))(reads:Finset Read)
variable (raw:Finset (Link N.val))(held:Finset (Link M.val))
variable (colored:Finset (Link N.val×Fin 3))

/-- Exact complete true physical final local occurrence
union. The coloured registry is literal physical label
image of the same actual original active coordinate bank,
not a cardinality or arbitrary independent standard normal. -/
def actualIntrinsicFinalLocalRawJan02:Finset (Link N.val):=
  keys.toFinset.biUnion R.keyRaw

def actualIntrinsicFinalLocalHeldJan02:Finset (Link M.val):=
  keys.toFinset.biUnion R.keyCoarse

def actualIntrinsicFinalLocalColoredJan02:Finset (Link N.val×Fin 3):=
  (keys.toFinset.biUnion R.keyZ).image w.loc

/-- Exact native original connected branch, plus literal
registry equalities. Every recorded query must be present,
and no additional freely chosen raw or explicit Z can
produce an alternate representation of this local leaf. -/
def actualIntrinsicFinalLocalRegistryPresentJan02:Prop:=
  keys.Nodup ∧ keys.toFinset=Finset.univ ∧
  R.table.completeRead.toFinset=reads ∧
  actualIntrinsicFinalLocalRawJan02 D SLog mult sites r Bset Kset O keys R=raw ∧
  actualIntrinsicFinalLocalHeldJan02 D SLog mult sites r Bset Kset O keys R=held ∧
  actualIntrinsicFinalLocalColoredJan02 D SLog mult sites r Bset Kset O keys R w=colored ∧
  ∃anchor∈keys,actualOldLaterBranchAdmissible432 DP SP mult Bset Kset O L cutN
    anchor Finset.univ X reads R.table

/-- Genuine all-Config local final graph source: both endpoints
of each actually retained coarse held link belong to its exact
local X, before the next-only final flag queries are appended.
No globally admitted branch or representative is needed. -/
theorem actualIntrinsicFinalLocalHeldEndpointsJan02
    (h:actualIntrinsicFinalLocalRegistryPresentJan02 D SLog mult sites r Bset Kset O keys R w
      L cutN X reads raw held colored)
    (e:Link M.val)(he:e∈held):
    toNativeSite e.1∈X∧toNativeSite (advance e.1 e.2)∈X:=by
  classical
  obtain ⟨hN,hFull,hReads,hRaw,hHeld,hZ,anchor,hAnchor,hA⟩:=h
  rw [←hHeld] at he
  obtain ⟨k,hk,hr⟩:=Finset.mem_biUnion.mp he
  have hD:=actualOldOrdinaryDecorateOwnerCoarseEndpoint432 (R.keyBase k)
    (R.keyRead k) (R.keyRaw k) (R.keyCoarse k) L e hr
  have hLift:∀x:NativeSite M.val,
      x∈ordinaryOutputCompleteSupport L (actualOldOrdinaryDecorateOwnerRead432
        (R.keyBase k) (R.keyRead k) (R.keyRaw k) (R.keyCoarse k))→x∈X:=by
    intro x hx
    have hx':x∈projectedDecoratedSupport N M L cutN
        (actualOldOrdinaryProjectedGraphAdapter432 cutN (R.table.decorated k)):=by
      rw [actualOldOrdinaryProjectedGraphAdapter_support432,R.decoratedExact hA.1 k]
      exact hx
    rw [←hA.2.2.1]
    unfold actualSelectedGasComponentSupport
    exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ k,hx'⟩
  exact ⟨hLift _ hD.1,hLift _ hD.2⟩

/-- On the true independently reconstructed final local graph,
every actual member key's original complete decorated support
is contained in the exact stored X (not only the queried raw links).
This is the local counterpart of the original global signature
support inclusion and uses no witness of a completed branch. -/
theorem actualIntrinsicFinalLocalProjectedSupportJan02
    (h:actualIntrinsicFinalLocalRegistryPresentJan02 D SLog mult sites r Bset Kset O keys R w
      L cutN X reads raw held colored)(k:Key):
    projectedDecoratedSupport N M L cutN
      (actualOldOrdinaryProjectedGraphAdapter432 cutN (R.table.decorated k))⊆X:=by
  obtain ⟨_,_,_,_,_,_,anchor,_,hA⟩:=h
  rw [←hA.2.2.1]
  intro x hx
  unfold actualSelectedGasComponentSupport
  exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ k,hx⟩

theorem actualIntrinsicFinalLocalOutputSupportJan02
    (h:actualIntrinsicFinalLocalRegistryPresentJan02 D SLog mult sites r Bset Kset O keys R w
      L cutN X reads raw held colored)(k:Key):
    (R.table.decorated k).outputSupport⊆X:=by
  intro x hx
  apply actualIntrinsicFinalLocalProjectedSupportJan02 D SLog mult sites r Bset Kset O keys R w
    L cutN X reads raw held colored h k
  rw [actualOldOrdinaryProjectedGraphAdapter_support432]
  exact Finset.mem_union_right _ hx

theorem actualIntrinsicFinalLocalOwnerHullJan02
    (h:actualIntrinsicFinalLocalRegistryPresentJan02 D SLog mult sites r Bset Kset O keys R w
      L cutN X reads raw held colored)(k:Key)(o:Owner)(hk:k.val=.inl o):
    actualOldGlobalFullOwnerHull432 sites r o⊆X:=by
  have ha:R.table.admissible:=by
    obtain ⟨_,_,_,_,_,_,anchor,_,hA⟩:=h
    exact hA.1
  exact (R.ownerHullRead ha k o hk).trans
    (actualIntrinsicFinalLocalOutputSupportJan02 D SLog mult sites r Bset Kset O keys R w
      L cutN X reads raw held colored h k)

/-- An actual coarse-site query token on any original
final local key determines physical membership in X, without
global admission. This is precisely the original graph read
adapter, not equality of arbitrary numerical supports. -/
theorem actualIntrinsicFinalLocalCoarseQueryJan02
    (h:actualIntrinsicFinalLocalRegistryPresentJan02 D SLog mult sites r Bset Kset O keys R w
      L cutN X reads raw held colored)(k:Key)(x:NativeSite M.val)
    (hx:(.coarseSite (fromNativeSite x):Read)∈R.keyRead k):x∈X:=by
  have ha:R.table.admissible:=by
    obtain ⟨_,_,_,_,_,_,anchor,_,hA⟩:=h
    exact hA.1
  apply actualIntrinsicFinalLocalProjectedSupportJan02 D SLog mult sites r Bset Kset O keys R w
    L cutN X reads raw held colored h k
  rw [actualOldOrdinaryProjectedGraphAdapter_support432,R.decoratedExact ha k]
  simpa using actualOldOrdinaryDecorateOwnerCoarseSite432 (R.keyBase k)
    (R.keyRead k) (R.keyRaw k) (R.keyCoarse k) L (fromNativeSite x) hx

/-- Direct exact structural field equality suffices for the
native final registry condition. Locality of these fields is
the actual original physical read/role/guard replay upstream;
this receiver does not assume equality of numerical values
or globally admissible outside completions. -/
variable (R':ActualIntrinsicLocalBranchRecordJan02 (I:=I) D SLog mult sites r Bset Kset O keys)
theorem actualIntrinsicFinalLocalRegistryReplayJan02
    (hTable:R.table=R'.table)
    (hRaw:∀k∈keys,R.keyRaw k=R'.keyRaw k)
    (hHeld:∀k∈keys,R.keyCoarse k=R'.keyCoarse k)
    (hZ:∀k∈keys,R.keyZ k=R'.keyZ k):
    actualIntrinsicFinalLocalRegistryPresentJan02 D SLog mult sites r Bset Kset O keys R w
      L cutN X reads raw held colored↔
    actualIntrinsicFinalLocalRegistryPresentJan02 D SLog mult sites r Bset Kset O keys R' w
      L cutN X reads raw held colored:=by
  classical
  have hr:actualIntrinsicFinalLocalRawJan02 D SLog mult sites r Bset Kset O keys R=
      actualIntrinsicFinalLocalRawJan02 D SLog mult sites r Bset Kset O keys R':=by
    unfold actualIntrinsicFinalLocalRawJan02
    exact Finset.biUnion_congr rfl (fun k hk=>hRaw k (List.mem_toFinset.mp hk))
  have hh:actualIntrinsicFinalLocalHeldJan02 D SLog mult sites r Bset Kset O keys R=
      actualIntrinsicFinalLocalHeldJan02 D SLog mult sites r Bset Kset O keys R':=by
    unfold actualIntrinsicFinalLocalHeldJan02
    exact Finset.biUnion_congr rfl (fun k hk=>hHeld k (List.mem_toFinset.mp hk))
  have hz:actualIntrinsicFinalLocalColoredJan02 D SLog mult sites r Bset Kset O keys R w=
      actualIntrinsicFinalLocalColoredJan02 D SLog mult sites r Bset Kset O keys R' w:=by
    unfold actualIntrinsicFinalLocalColoredJan02
    rw [Finset.biUnion_congr rfl (fun k hk=>hZ k (List.mem_toFinset.mp hk))]
  unfold actualIntrinsicFinalLocalRegistryPresentJan02
  rw [hTable,hr,hh,hz]

end
end Step17Source.Occupied.Marked
