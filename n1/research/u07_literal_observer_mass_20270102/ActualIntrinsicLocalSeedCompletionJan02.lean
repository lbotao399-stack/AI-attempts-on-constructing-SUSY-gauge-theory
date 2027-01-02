import ActualCorrectedOwnerBoundaryReplayJan02
import OriginalActualChosenSeedSector851
import ActualOldFinalOutputFlagPredicateRead432

/-! Actual intrinsic prior leaf local sector source on EVERY
held Config. Fine/noise choices are finite original sector
labels, not newly sampled probabilities. Outside their genuine
local query take the canonical absent choice; ALL actual
Bad(V) are retained, including outside. No global packing
admission test is used for the local activity. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualChosenSeedSector851 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
open XuGap.ActualOutputBadMagnitudeCoverage851
open XuGap.ActualCorrectedOwnerBoundaryReplayJan02
noncomputable section
variable {F B Site:Type}[DecidableEq F][DecidableEq B][DecidableEq Site]
local notation "RawSeed"=>F⊕(B⊕Site)

structure ActualIntrinsicSeedBitQueryJan02 where
  fineRead:Finset F
  noiseRead:Finset B
  badRead:Finset Site
  fineYes:Finset F
  noiseYes:Finset B
  badYes:Finset Site
  fineSub:fineYes⊆fineRead
  noiseSub:noiseYes⊆noiseRead
  badSub:badYes⊆badRead
variable (q:ActualIntrinsicSeedBitQueryJan02 (F:=F)(B:=B)(Site:=Site))

def actualIntrinsicSeedReadJan02:Finset RawSeed:=
  actualChosenSeeds q.fineRead q.noiseRead q.badRead
def actualIntrinsicSeedYesJan02:Finset RawSeed:=
  actualChosenSeeds q.fineYes q.noiseYes q.badYes

/-- Complete physical primary selected label carrier of a
local trace. Use literal actual total Bad; choose unqueried
fine/noise labels absent, not globally admitted witness. -/
def actualIntrinsicSeedCompletionJan02(Bad:Finset Site):Finset RawSeed:=
  actualChosenSeeds q.fineYes q.noiseYes Bad

def actualIntrinsicBadPresenceJan02(Bad:Finset Site):Prop:=
  Bad∩q.badRead=q.badYes

theorem actualIntrinsicSeedBitCompletionJan02(Bad:Finset Site)
    (h:actualIntrinsicBadPresenceJan02 q Bad)
    (u:RawSeed)(hu:u∈actualIntrinsicSeedReadJan02 q):
    u∈actualIntrinsicSeedCompletionJan02 q Bad↔u∈actualIntrinsicSeedYesJan02 q:=by
  rcases u with x|x|x
  · simp [actualIntrinsicSeedCompletionJan02,actualIntrinsicSeedYesJan02,actualChosenSeeds]
  · simp [actualIntrinsicSeedCompletionJan02,actualIntrinsicSeedYesJan02,actualChosenSeeds]
  · have hx:x∈q.badRead:=by
      simpa [actualIntrinsicSeedReadJan02,actualChosenSeeds] using hu
    have hh:=congrArg (fun s:Finset Site=>x∈s) h
    simpa [actualIntrinsicSeedCompletionJan02,actualIntrinsicSeedYesJan02,
      actualChosenSeeds,hx] using hh

/-- An actual global originally chosen sector which realizes
the local bits agrees with the canonical local completion
on exactly those original queries. No global indicator
appears in this equality. -/
theorem actualIntrinsicSeedCanonicalCompletionJan02(Sf:Finset F)(Sn:Finset B)(Bad:Finset Site)
    (hF:Sf∩q.fineRead=q.fineYes)(hN:Sn∩q.noiseRead=q.noiseYes)
    (hB:actualIntrinsicBadPresenceJan02 q Bad)(u:RawSeed)
    (hu:u∈actualIntrinsicSeedReadJan02 q):
    u∈actualChosenSeeds Sf Sn Bad↔u∈actualIntrinsicSeedCompletionJan02 q Bad:=by
  rcases u with x|x|x
  · have hx:x∈q.fineRead:=by
      simpa [actualIntrinsicSeedReadJan02,actualChosenSeeds] using hu
    have hh:=congrArg (fun s:Finset F=>x∈s) hF
    simpa [actualIntrinsicSeedCompletionJan02,actualChosenSeeds,hx] using hh
  · have hx:x∈q.noiseRead:=by
      simpa [actualIntrinsicSeedReadJan02,actualChosenSeeds] using hu
    have hh:=congrArg (fun s:Finset B=>x∈s) hN
    simpa [actualIntrinsicSeedCompletionJan02,actualChosenSeeds,hx] using hh
  · simp [actualIntrinsicSeedCompletionJan02,actualChosenSeeds]

/-- Physical Bad checks are local on actual coarse output
face halo reads, not a new global field constraint. -/
section NativeBad
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq C]
variable (X:Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
variable (V':Config M.val)
variable (Q:ActualIntrinsicSeedBitQueryJan02 (F:=F)(B:=B)(Site:=NativeSite M.val))
theorem actualIntrinsicBadPresenceLocalJan02
    (hV:∀e∈actualOldFinalFlagOnlyReads432 X Q.badRead,V' e=X.V e):
    actualIntrinsicBadPresenceJan02 Q (actualOutputBadSites X)↔
      actualIntrinsicBadPresenceJan02 Q (actualOutputBadSites
        ({X with V:=V'}:Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))):=by
  unfold actualIntrinsicBadPresenceJan02
  rw [actualOldFinalFlagOnlyReads_local432 X Q.badRead V' hV]
end NativeBad

section Owner
variable {S:Type}[Fintype S][DecidableEq S]
variable (adj:S→S→Prop)(A C:Finset S)(root:S)

/-- A literal intrinsic owner label with internal connectivity
checks and full ONE potential neighbor boundary membership.
A local component can exist even if no global outside
completion can meet its separate packing coverage. -/
def actualIntrinsicOwnerPresenceJan02:Prop:=
  root∈C ∧
  (∀x∈C,ActualOwnerReachJan02 adj C root x) ∧
  C⊆A ∧
  (∀x∈C,∀y,adj x y→y∈A→y∈C)

theorem actualIntrinsicOwnerPresenceIffJan02:
    actualIntrinsicOwnerPresenceJan02 adj A C root↔
      root∈C∧actualOwnerRawKeysJan02 adj A root=C:=by
  constructor
  · rintro ⟨hr,hconn,hsub,hclose⟩
    refine ⟨hr,Finset.ext fun x=>?_⟩
    rw [actualOwnerRawKeysMemJan02]
    constructor
    · intro hx
      induction hx with
      | start _=>exact hr
      | extend _ hy ha ih=>exact hclose _ ih _ ha hy
    · intro hx
      have h:=hconn x hx
      induction h with
      | start hmem=>exact .start (hsub hmem)
      | extend _ hmem ha ih=>exact .extend ih (hsub hmem) ha
  · rintro ⟨hr,hC⟩
    have reach:∀x∈C,ActualOwnerReachJan02 adj A root x:=fun x hx=>
      (actualOwnerRawKeysMemJan02 adj A root x).mp (hC.symm ▸ hx)
    refine ⟨hr,?_,?_,?_⟩
    · intro x hx
      have hh:=reach x hx
      induction hh with
      | start _=>exact .start hr
      | @extend y z hy hz ha ih=>
        have hzC:z∈C:=hC ▸ (actualOwnerRawKeysMemJan02 adj A root z).mpr
          (.extend hy hz ha)
        exact .extend ih hzC ha
    · intro x hx
      exact actualOwnerReachSelectedJan02 (reach x hx)
    · intro x hx y ha hy
      exact hC ▸ (actualOwnerRawKeysMemJan02 adj A root y).mpr
        (.extend (reach x hx) hy ha)

/-- Only the actual stored possible boundary query is needed
to transfer local owner existence. No global reachability
claim is assumed in either primary completion. -/
theorem actualIntrinsicOwnerPresenceLocalJan02(A':Finset S)
    (h:∀x∈actualOwnerBoundaryQueryJan02 adj C,x∈A↔x∈A'):
    actualIntrinsicOwnerPresenceJan02 adj A C root↔
      actualIntrinsicOwnerPresenceJan02 adj A' C root:=by
  constructor
  · rintro ⟨hr,hconn,hsub,hclose⟩
    exact ⟨hr,hconn,
      fun x hx=>(h x (actualOwnerBoundaryMemberJan02 _ _ _ hx)).mp (hsub hx),
      fun x hx y ha hy=>hclose x hx y ha ((h y
        (actualOwnerBoundaryNeighborJan02 _ _ _ _ hx ha)).mpr hy)⟩
  · rintro ⟨hr,hconn,hsub,hclose⟩
    exact ⟨hr,hconn,
      fun x hx=>(h x (actualOwnerBoundaryMemberJan02 _ _ _ hx)).mpr (hsub hx),
      fun x hx y ha hy=>hclose x hx y ha ((h y
        (actualOwnerBoundaryNeighborJan02 _ _ _ _ hx ha)).mp hy)⟩
end Owner
end
end Step17Source.Occupied.Marked
