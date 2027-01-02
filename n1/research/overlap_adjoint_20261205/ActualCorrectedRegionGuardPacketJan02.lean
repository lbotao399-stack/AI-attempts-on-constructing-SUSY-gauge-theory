import ActualCorrectedPaddedStencilJan02
import ActualCorrectedOwnerBoundaryReplayJan02
import ActualCReversePhysicalSeedQueriesJan02
import ActualEmittedWindowMaskQueriesJan02

/-! Literal raw physical pad query and owner-boundary decision
packet. Fine/noise selection bits are structural source keys, not
new raw numerical fine-link tests. Only actual output Bad(V)
needs the complete physical coarse flag reads. Source-only. -/
namespace Step17Source.Occupied.Marked
noncomputable section
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.ExplicitRawC234Jan02
open XuGap
open XuGap.NativeSchwartz XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualCorrectedOwnerBoundaryReplayJan02
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Y"=>NativeSite M.val
local notation "RawSeed"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕Y)
local notation "Read"=>OldPhysicalRead (N:=N)(M:=M)
variable (X:Input (n:=N.val)(m:=M.val)(F:=RegisteredFace N.val)(B:=RegisteredBond M.val)
  (C:=RegisteredFace M.val)(K:=RegisteredComplement M.val))
variable (L:ℕ)(cutN:Paper.Lattice N)(b:ℕ)
local notation "sites"=>actualCorrectedPossibleSeedSitesJan02 X L (id:Y→Y)

def actualRegionPadBallJan02 (e:ActualMidStoredLink432 N):Finset Y:=by
  classical
  exact Finset.univ.filter (fun y=>∃x∈actualMIDOwnerAdjacencyProjection432 (M:=M) L cutN e,
    dist x y≤(b:ℝ))

/-- All actual pad candidates are among the reverse possible
seed labels in the true physical anchor ball. For a fixed
stored link its actual adjacency projection is nonempty. -/
theorem actualRegionPadReverseQueryJan02 (e:ActualMidStoredLink432 N)
    (hNonempty:(actualMIDOwnerAdjacencyProjection432 (M:=M) L cutN e).Nonempty):
    actualCorrectedPadSeedQueryJan02 X L cutN b (id:Y→Y) e⊆
      actualCReverseSeedLabels X L (id:Y→Y) (actualRegionPadBallJan02 L cutN b e):=by
  classical
  intro s hs
  have hp: e∈actualCorrectedPhysicalPadJan02 X L cutN b (id:Y→Y) s:=
    (Finset.mem_filter.mp hs).2
  obtain ⟨x,hx⟩:=hNonempty
  obtain ⟨y,hy,hd⟩:=(Finset.mem_filter.mp hp).2 x hx
  exact (actualCReverseSeedLabels_mem X L (id:Y→Y) _ s).mpr
    ⟨y,hy,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,hd⟩⟩

/-- True candidate output-flag site labels in a structural seed
query. Fine and noise choices are not promoted to raw U operands. -/
def actualRegionQueriedBadSitesJan02 (Q:Finset RawSeed):Finset Y:=by
  classical
  exact Finset.univ.filter (fun y=>Sum.inr (Sum.inr y)∈Q)

def actualRegionQuerySupportJan02 (Q:Finset RawSeed):Finset Y:=
  Q.biUnion sites

def actualRegionQueryHeldJan02 (Q:Finset RawSeed):Finset (Link M.val):=
  (actualRegionQueriedBadSitesJan02 Q).biUnion
    (fun y=>actualOldIncomingFlagCompleteReads432 (fromNativeSite y))

/-- Fixed original physical site/link order on added geometric
query reads. Do not reorder the original B numerical word or
the original complete path read sequence. -/
def actualRegionQueryReadsJan02 [LinearOrder Y][LinearOrder (Link M.val)]
    (Q:Finset RawSeed):List Read :=
  ((actualRegionQuerySupportJan02 X L Q).sort (·≤·)).map
    (fun y=>.coarseSite (fromNativeSite y))++
  ((actualRegionQueryHeldJan02 Q).sort (·≤·)).map ActualOldPhysicalRead432.coarse

def actualRegionStoredPadQueryReadsJan02 [LinearOrder Y][LinearOrder (Link M.val)]
    (e:ActualMidStoredLink432 N):List Read :=
  actualRegionQueryReadsJan02 X L
    (actualCorrectedPadSeedQueryJan02 X L cutN b (id:Y→Y) e)

/-- One genuine region guard: preserve the literal original B
owner guard reads, and add only the finite raw-key owner boundary
decision dependencies. The actual priority is one coordinate of
the same original sample, keyed by the least raw owner label. -/
def actualRegionOwnerGuardReadsJan02 [LinearOrder Y][LinearOrder (Link M.val)]
    (r:ℝ)(C:Finset RawSeed)(originalB:List Read):List Read :=
  originalB++actualRegionQueryReadsJan02 X L
    (actualOwnerBoundaryQueryJan02
      (actualPotentialFullOwnerAdjJan02 sites r) C)

/-- Fresh split of the original region membership query. The
Bad face numerical values are raw V, not repaired Us. Keep the
same physical candidate site geometry here and register the
actualRegionQueryHeldJan02 separately in the direct held packet.
The old unsplit function is retained for legacy replay. -/
def actualRegionQuerySiteReadsJan02 [LinearOrder Y](Q:Finset RawSeed):List Read:=
  ((actualRegionQuerySupportJan02 X L Q).sort (·≤·)).map
    (fun y=>.coarseSite (fromNativeSite y))

def actualRegionStoredPadQuerySiteReadsJan02 [LinearOrder Y]
    (e:ActualMidStoredLink432 N):List Read:=
  actualRegionQuerySiteReadsJan02 X L
    (actualCorrectedPadSeedQueryJan02 X L cutN b (id:Y→Y) e)

def actualRegionOwnerGuardSiteReadsJan02 [LinearOrder Y]
    (r:ℝ)(C:Finset RawSeed)(originalB:List Read):List Read:=
  originalB++actualRegionQuerySiteReadsJan02 X L
    (actualOwnerBoundaryQueryJan02 (actualPotentialFullOwnerAdjJan02 sites r) C)

end
end Step17Source.Occupied.Marked
