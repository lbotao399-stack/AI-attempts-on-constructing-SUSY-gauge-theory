import B7ActualOldWholeSiteCompleteFreezeRemote432
import ActualCReversePhysicalSeedQueriesJan02
import ActualCPhysicalForestTagQueriesJan02
import ActualOldIncomingRawFlagBadMeasurable432

/-! Full true prior E/K mask-query packet on the actual
physical stage before final graph. The H600 remote support
alone is not the numerical/coarse/auxiliary dependency
registry. Every potential typed seed intersecting the exact
query (including negative bits), and every original possible
tree tag and raw coarse Bad face read, must remain. No new
active z, numerical U factor, or independent seed price. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.ExplicitRawC234Jan02
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851
noncomputable section
variable {N M:ℕ+}{E I:Type}[DecidableEq E][Fintype I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (step:ActualOrdinaryHistoryStep)(r:ℝ)
variable (Xseed:Input (n:=N.val)(m:=M.val)(F:=RegisteredFace N.val)(B:=RegisteredBond M.val)
  (C:=RegisteredFace M.val)(K:=RegisteredComplement M.val))
local notation "Y"=>NativeSite M.val
local notation "RawSeed"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕Y)
local notation "Packet"=>ActualOldCurrentReadPacket432 N.val M.val I

/-- Every actual positive/negative active/frozen query on
the given physical argument set, with both endpoint balls.
This is structural, not a numerical raw U query at every
site in the ball. -/
def actualIntrinsicPriorArgumentQueryJan02(args:Finset (Link N.val)):Finset Y:=
  args.biUnion (actualOldWholeSiteFreezeSeedTests432 (N:=N)(M:=M) step.L r)

variable (mult:E→ℕ)
variable (R:ActualOldWholeSiteRemoteRead432 (N:=N)(M:=M) mult)
variable (c:Σe:E,Fin(mult e))
variable (raw orbitRaw:Finset (Link N.val))

/-- True remote H600/nested tests PLUS full original actual
numeric raw and colour-orbit active-mask tests; orbit is
a structural dependency, not a new numeric branch. -/
def actualIntrinsicPriorERemoteTestLinksJan02:Finset (Link N.val):=
  actualOldWholeSiteFreezeTestLinks432 step.L r R c∪raw∪orbitRaw

def actualIntrinsicPriorECompleteQueryJan02:Finset Y:=
  actualOldWholeSiteCompleteRemoteQuery432 step.L r R c∪
    actualIntrinsicPriorArgumentQueryJan02 step r (raw∪orbitRaw)

variable (Q:Finset Y)(test:Finset (Link N.val))

/-- Original actual possible typed labels and one-parent
physical FrameOrder tag reads on this actual query. -/
def actualIntrinsicPriorQuerySeedLabelsJan02:Finset RawSeed:=
  actualCReverseSeedLabels Xseed step.L (id:Y→Y) Q

def actualIntrinsicPriorQueryTreeTagsJan02:Finset (Site M.val):=
  actualCPhysicalTreeTagReads (M:=M) step test

/-- Complete graph support of all true potential typed seed
geometry and actual tree tags, after one genuine reverse
incidence. Do not recurse from added support as a new
numeric or seed event test. -/
def actualIntrinsicPriorQuerySupportJan02:Finset Y:=
  Q∪(actualIntrinsicPriorQuerySeedLabelsJan02 step Xseed Q).biUnion
    (actualCorrectedPossibleSeedSitesJan02 Xseed step.L (id:Y→Y))∪
  (actualIntrinsicPriorQueryTreeTagsJan02 step test).image toNativeSite

/-- Every literal Bad(V) face read at actual queried site;
a Bad label is precisely the singleton site, so only this Q
requires a raw coarse numerical test. Fine/noise negative
choices are discrete history bits, not fake raw U reads. -/
def actualIntrinsicPriorQueryPacketJan02:Packet:=
  {held:=Q.biUnion fun y=>actualOldIncomingFlagCompleteReads432 (fromNativeSite y),
    siteTags:=actualIntrinsicPriorQueryTreeTagsJan02 step test}

@[simp] theorem actualIntrinsicPriorQueryPacketNoZJan02:
    (actualIntrinsicPriorQueryPacketJan02 (I:=I) step Q test).z=∅:=rfl

@[simp] theorem actualIntrinsicPriorQueryPacketNoRawJan02:
    (actualIntrinsicPriorQueryPacketJan02 (I:=I) step Q test).raw=∅:=rfl

theorem actualIntrinsicPriorQueryHeldContainsJan02(y:Y)(hy:y∈Q)(e:Link M.val)
    (he:e∈actualOldIncomingFlagCompleteReads432 (fromNativeSite y)):
    e∈(actualIntrinsicPriorQueryPacketJan02 (I:=I) step Q test).held:=
  Finset.mem_biUnion.mpr ⟨y,hy,he⟩


/-- Every actual possible queried typed seed has its true
physical incident sites in the registered support. Combined
with the original mandatory owner's full hull inclusion,
this is the actual graph-join witness for recovering positive
query answers from the local mandatory raw owner union. -/
theorem actualIntrinsicPriorQuerySeedSitesIncludedJan02
    (s:RawSeed)(hs:s∈actualIntrinsicPriorQuerySeedLabelsJan02 step Xseed Q):
    actualCorrectedPossibleSeedSitesJan02 Xseed step.L (id:Y→Y) s⊆
      actualIntrinsicPriorQuerySupportJan02 step Xseed Q test:=by
  intro y hy
  unfold actualIntrinsicPriorQuerySupportJan02
  exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨s,hs,hy⟩))

theorem actualIntrinsicPriorQuerySeedWitnessJan02
    (s:RawSeed)(hs:s∈actualIntrinsicPriorQuerySeedLabelsJan02 step Xseed Q):
    ∃y∈actualCorrectedPossibleSeedSitesJan02 Xseed step.L (id:Y→Y) s,
      y∈actualIntrinsicPriorQuerySupportJan02 step Xseed Q test:=by
  obtain ⟨y,hy,_⟩:=(actualCReverseSeedLabels_mem Xseed step.L (id:Y→Y) Q s).mp hs
  exact ⟨y,hy,actualIntrinsicPriorQuerySeedSitesIncludedJan02 step Xseed Q test s hs hy⟩

variable (Sf Sf':Finset (RegisteredFace N.val))(Sn Sn':Finset (RegisteredBond M.val))
variable (Bad Bad':Finset Y)
local notation "S0"=>actualChosenSeeds Sf Sn Bad
local notation "S1"=>actualChosenSeeds Sf' Sn' Bad'
local notation "site0"=>generatedSeedSites Xseed step.L (id:Y→Y) Sf Sn Bad
local notation "site1"=>generatedSeedSites Xseed step.L (id:Y→Y) Sf' Sn' Bad'

/-- Direct physical site membership equivalence for exactly
this Q from its true possible typed seed selection bits.
No common selected subtype or global seed set is assumed. -/
theorem actualIntrinsicPriorQuerySiteReplayJan02
    (h:∀s∈actualIntrinsicPriorQuerySeedLabelsJan02 step Xseed Q,s∈S0↔s∈S1)
    (y:Y)(hy:y∈Q):
    (∃s:S0,y∈site0 s)↔∃s:S1,y∈site1 s:=by
  constructor
  · rintro ⟨s,hs⟩
    have hp:y∈actualCorrectedPossibleSeedSitesJan02 Xseed step.L (id:Y→Y) s.val:=hs
    have hq:s.val∈actualIntrinsicPriorQuerySeedLabelsJan02 step Xseed Q:=
      (actualCReverseSeedLabels_mem Xseed step.L (id:Y→Y) Q s.val).mpr ⟨y,hp,hy⟩
    exact ⟨⟨s.val,(h s.val hq).mp s.property⟩,hp⟩
  · rintro ⟨s,hs⟩
    have hp:y∈actualCorrectedPossibleSeedSitesJan02 Xseed step.L (id:Y→Y) s.val:=hs
    have hq:s.val∈actualIntrinsicPriorQuerySeedLabelsJan02 step Xseed Q:=
      (actualCReverseSeedLabels_mem Xseed step.L (id:Y→Y) Q s.val).mpr ⟨y,hp,hy⟩
    exact ⟨⟨s.val,(h s.val hq).mpr s.property⟩,hp⟩

end
end Step17Source.Occupied.Marked
