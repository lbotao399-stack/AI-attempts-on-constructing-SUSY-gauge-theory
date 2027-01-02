import ActualExplicitTraceOrbitReplayJan02

/-! Exact cross-primary member read replay on the SAME actual resolved
open and pair source. Owner types and ordinal domains may differ;
only actual member keys are matched, with literal physical absolute
labels. The fixed-reference path transport precedes this receiver.
Source-only, no native replay. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
  XuGap.ActualFiniteSU2OverlapU01
variable {N:ℕ+} {Out Read A B GA GB:Type}
  [DecidableEq Read] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [DecidableEq GA] [DecidableEq GB] [Fintype Out] [LinearOrder Out]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "K0"=>ActualSlots (Slot N.val)
variable (OP:PathMatrix K0 Out)(CP:PathMatrix K0 K0)
local notation "Label"=>ActualExplicitAbsoluteSlotLabelJan02 OP CP
variable (rO:ActualPathReadRegistry432 OP Read)(rC:ActualPathReadRegistry432 CP Read)
variable (a:A→List Label)(b:B→List Label)(ca:A→GA)(cb:B→GB)(k:A)(l:B)

/-- The actual local orbit closure depends only on the member-key
absolute assignments. Transporting each member in both directions
is enough: no equivalence of the entire original global key types,
no extra global completion and no equality of outside records. -/
theorem actualExplicitTraceOrbitCrossPrimaryJan02
    (hown:a k=b l)
    (hforward:∀q,ca q=ca k→∃q',cb q'=cb l∧a q=b q')
    (hbackward:∀q',cb q'=cb l→∃q,ca q=ca k∧a q=b q'):
    actualExplicitTraceOrbitReadsJan02 OP CP a rO rC ca k=
      actualExplicitTraceOrbitReadsJan02 OP CP b rO rC cb l:=by
  classical
  ext v
  unfold actualExplicitTraceOrbitReadsJan02
  simp only [Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨q,hq,z,hz,hv⟩
    obtain ⟨q',hq',he⟩:=hforward q hq
    refine ⟨q',hq',z,?_,hv⟩
    rw [←he,←hown]
    exact hz
  · rintro ⟨q',hq',z,hz,hv⟩
    obtain ⟨q,hq,he⟩:=hbackward q' hq'
    refine ⟨q,hq,z,?_,hv⟩
    rw [he,hown]
    exact hz

end Step17Source.Occupied.Marked
