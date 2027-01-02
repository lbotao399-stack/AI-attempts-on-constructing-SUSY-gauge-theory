import ActualCorrectedFreshShortRadialEndpointJan02

/-! Exact local fine endpoint from the actual no-frozen numerical reads
and absence of active coordinates outside the actual fine argument set.
No endpoint Q assertion or assumed global raw-field equality. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualReplicaPlaquette851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualSelectedGramWindowBinding851
open scoped BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "RR" => ActualOldAllChannelInputRow432 N M
local notation "Col" => Link N.val×Fin 3
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (Dcopy:H→ActualSixPhysicalRows851.Rows F B (RegisteredFace M.val) (RegisteredComplement M.val))
variable (selected:H→InputRow F B→Bool)(localRows:Finset RR)
variable (UF:Config N.val)(z:A.used→ℝ)(V:Config M.val)(L:ℕ)
variable (fineRead Fargs:Finset (Link N.val))

theorem actualCorrectedShortAffineCoordinateNoLocJan02(q:Col)
    (h:¬∃i:I,A.w.loc i=q):
    actualCorrectedShortAffineCoordinateJan02 A Dcopy selected localRows z q=0:=by
  simp [actualCorrectedShortAffineCoordinateJan02,actualHeldCoordinate,h]

/-- The endpoint at s=1 really reconstructs the original local
unmasked coordinates, not an arbitrary hRead equality.
For each nonargument numerical fine link there is no coordinate
in the original active image. The actual frozen test is false on
all the numerical reads. Off the numerical read set the radial
field never changes Uan. -/
theorem actualCorrectedRadialFineOneNoFrozenJan02
    (hcopy:A.Ubar=centeredReplica (n:=N.val) L V)
    (hNF:∀e∈fineRead,A.frozen e=false)
    (hLoc:∀e∈fineRead,e∉Fargs→∀c:Fin 3,¬∃i:I,A.w.loc i=(e,c)):
    actualCorrectedRadialFineJan02
      (actualCorrectedShortAffineNativeFieldJan02 A Dcopy selected localRows UF A.frozen z)
      V L fineRead Fargs
      (actualCorrectedShortAffineCoordinateJan02 A Dcopy selected localRows z) 1=
      actualCorrectedShortAffineNativeFieldJan02 A Dcopy selected localRows UF A.frozen z:=by
  apply actualCorrectedRadialFineOneJan02
  intro e he
  have hfield:
      actualCorrectedShortAffineNativeFieldJan02 A Dcopy selected localRows UF A.frozen z e=
        actualFrameExpGroup (fun c=>actualCorrectedShortAffineCoordinateJan02 A Dcopy selected localRows z (e,c)) *
          A.Ubar e:=by
    simp [actualCorrectedShortAffineNativeFieldJan02,actualHeldNativeField,
      actualCorrectedShortAffineCoordinateJan02,hNF e he]
  rw [hfield,hcopy]
  by_cases hf:e∈Fargs
  · simp [hf]
  · have hz:(fun c:Fin 3=>actualCorrectedShortAffineCoordinateJan02 A Dcopy selected localRows z (e,c))=0:=by
      funext c
      exact actualCorrectedShortAffineCoordinateNoLocJan02 A Dcopy selected localRows z (e,c) (hLoc e he hf c)
    rw [hz,actualFrameExpGroupZero432]
    simp [hf]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualCorrectedRadialFineOneNoFrozenJan02
