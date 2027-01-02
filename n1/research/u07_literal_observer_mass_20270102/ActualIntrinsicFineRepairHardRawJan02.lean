import ActualIntrinsicCorrectedAssignmentQueryJan02
import ActualIntrinsicMandatoryBroadHardJan02
import B7ActualOldRHSXiPhysicalReadAttachment432

/-! Actual hard held-link roster for corrected fine repair.
Incoming is literal repaired fine-read token, not arbitrary
raw/column metadata. Every incoming token in correctedFineRead
is on a true selected declared pad. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.OriginalMaskedOneSiteBanksJan02
open XuGap XuGap.NativeSchwartz XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
  XuGap.ActualCommonTreeGauge851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Read"=>ActualOldPhysicalRead432 N.val M.val
variable (Xseed:Input (n:=N.val)(m:=M.val)(F:=RegisteredFace N.val)
  (B:=RegisteredBond M.val)(C:=RegisteredFace M.val)(K:=RegisteredComplement M.val))
variable (L:ℕ)(regionCutF:Paper.Lattice N)(b:ℕ)
variable [LinearOrder (NativeSite M.val)]
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
variable (Bad:Finset (NativeSite M.val))(F0:CommonForest N.val)
local notation "assigned"=>actualIntrinsicAssignedFromPadJan02 Xseed L regionCutF b Sf Sn Bad
local notation "query"=>actualIntrinsicAssignmentSiteReadsJan02 Xseed L regionCutF b

theorem actualIntrinsicAssignmentNoIncomingJan02(e l:Link N.val):
    (.incoming l:Read)∉query e:=by
  unfold actualIntrinsicAssignmentSiteReadsJan02 actualRegionStoredPadQuerySiteReadsJan02
    actualRegionQuerySiteReadsJan02
  simp

theorem actualIntrinsicCorrectedFineIncomingAssignedJan02(e l:Link N.val)
    (h:(.incoming l:Read)∈correctedFineRead N M L assigned F0
      (fun q=>[.raw q]) (fun q=>[.incoming q]) query (fun q=>[.coarse q]) e):
    l∈assigned∧l∈completeFineRead F0 e:=by
  classical
  unfold correctedFineRead at h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨q,hq,hread⟩:=List.mem_flatMap.mp h
    by_cases ha:q∈assigned
    · have hnone:=actualIntrinsicAssignmentNoIncomingJan02 Xseed L regionCutF b q l
      have hl:l=q:=by simpa [ha,hnone] using hread
      subst l
      exact ⟨ha,Finset.mem_toList.mp hq⟩
    · have hnone:=actualIntrinsicAssignmentNoIncomingJan02 Xseed L regionCutF b q l
      simp [ha,hnone] at hread
  · obtain ⟨q,_,hread⟩:=List.mem_flatMap.mp h
    simp at hread

/-- Literal hard fine repair raw set, owning cell closure of
every requested incoming token. This is exactly the original
RHS physical repair decoder; no added covariance-only raw
coordinates are classified as hard by this definition. -/
def actualIntrinsicFineRepairHardRawJan02
    (RF:ActualOldRHSRepairInstruction432 (n:=N.val))
    (rs:List Read)(active:Link N.val→Bool):Finset (Link N.val):=
  (actualOldRHSFineRepairRawClosure432 RF rs).filter fun e=>active e=true

end
end Step17Source.Occupied.Marked
