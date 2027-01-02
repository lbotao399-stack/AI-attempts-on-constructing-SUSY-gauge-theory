import ActualOldPhysicalTwoListOwnerDecoration432
import ActualOldWholeSiteTensorDecorationResolution432

/-! Actual source-only owner path dependency saturation for the original
three-list selected Wick assignment. The original ordered numerical
record and factorial are unchanged. Erase only the adjoint color index;
the fine site, spin, particle/hole and list tag remain. This is the
physical read union needed before the commonized FullRaw decoder.
No native replay or complete population assertion. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRecordPathAssignments851
  XuGap.ActualPathMatrixWickRead851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948

variable {N M : ℕ+} {Read Owner : Type}
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
variable [DecidableEq Read] [DecidableEq Owner]

/-- Not the original class including owner/source: the matching exchange
may move a decoration among different owners at the same physical
color fiber. Retain all other external labels. -/
def actualColorOrbitSlotClassJan02 (s : ActualSlots (Slot N.val)) :
    ActualSlots (Site N.val × Fin 4) :=
  let g : Slot N.val → Site N.val × Fin 4 := fun x => (x.1,x.2.1)
  s.map g (fun v => v.map (fun a => a.map g g) (fun a => a.map g g))

variable {n : ℕ}
variable (key : Fin n ↪ ActualSlots (Slot N.val))
variable (own : ActualSlots (Slot N.val) → Option Owner)
variable (reads : Fin n → List Read)

/-- Union of genuine original leg dependency lists, not the numerical
ordered product. The saturation attaches all path/read alternatives at
one physical color fiber to each actual original owner at that fiber. -/
def actualColorOrbitOwnerReadSetJan02 (r : Owner) : Finset Read := by
  classical
  exact ((Finset.univ : Finset (Fin n)).filter fun j =>
    ∃ i : Fin n, own (key i) = some r ∧
      actualColorOrbitSlotClassJan02 (key i) =
        actualColorOrbitSlotClassJan02 (key j)).biUnion
    (fun j => (reads j).toFinset)

theorem actualColorOrbitOwnerReadMemJan02 (r : Owner) (v : Read) :
    v ∈ actualColorOrbitOwnerReadSetJan02 key own reads r ↔
      ∃ i j : Fin n, own (key i) = some r ∧
        actualColorOrbitSlotClassJan02 (key i) =
          actualColorOrbitSlotClassJan02 (key j) ∧
        v ∈ reads j := by
  classical
  unfold actualColorOrbitOwnerReadSetJan02
  simp only [Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,
    true_and,List.mem_toFinset]
  constructor
  · rintro ⟨j,⟨i,hi,hij⟩,hv⟩
    exact ⟨i,j,hi,hij,hv⟩
  · rintro ⟨i,j,hi,hij,hv⟩
    exact ⟨j,⟨i,hi,hij⟩,hv⟩

theorem actualColorOrbitOwnerReadContainsJan02 (i : Fin n) (r : Owner)
    (hi : own (key i) = some r) (v : Read) (hv : v ∈ reads i) :
    v ∈ actualColorOrbitOwnerReadSetJan02 key own reads r :=
  (actualColorOrbitOwnerReadMemJan02 key own reads r v).mpr
    ⟨i,i,hi,rfl,hv⟩

/-- Every added dependency is already a genuine global original
read. Conversely if each original leg has a physical owner, the
union over all owners preserves the exact global dependency set. -/
theorem actualColorOrbitOwnerGlobalJan02 (v : Read)
    (hOwn : ∀ i : Fin n, ∃ r, own (key i) = some r) :
    (∃ r, v ∈ actualColorOrbitOwnerReadSetJan02 key own reads r) ↔
      ∃ j : Fin n, v ∈ reads j := by
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨i,j,hi,hij,hv⟩ :=
      (actualColorOrbitOwnerReadMemJan02 key own reads r v).mp hr
    exact ⟨j,hv⟩
  · rintro ⟨j,hj⟩
    obtain ⟨r,hr⟩ := hOwn j
    exact ⟨r,actualColorOrbitOwnerReadContainsJan02 key own reads j r hr v hj⟩

/-- Reassigning true reads by a physical color-fiber permutation does
not change the common owner dependency roster. This is a dependency
identity, not a claim that every branch has the same numerical value. -/
theorem actualColorOrbitOwnerPermJan02 (e : Fin n ≃ Fin n)
    (he : ∀ i, actualColorOrbitSlotClassJan02 (key (e i)) =
      actualColorOrbitSlotClassJan02 (key i)) (r : Owner) :
    actualColorOrbitOwnerReadSetJan02 key own (fun i => reads (e i)) r =
      actualColorOrbitOwnerReadSetJan02 key own reads r := by
  ext v
  rw [actualColorOrbitOwnerReadMemJan02,actualColorOrbitOwnerReadMemJan02]
  constructor
  · rintro ⟨i,j,hi,hij,hv⟩
    exact ⟨i,e j,hi,hij.trans (he j).symm,hv⟩
  · rintro ⟨i,j,hi,hij,hv⟩
    refine ⟨i,e.symm j,hi,?_,?_⟩
    · exact hij.trans (by simpa using he (e.symm j))
    · simpa using hv

section ActualAssignment
variable
    (O : PathMatrix (ActualSlots (Slot N.val)) (SignedSlot (Slot M.val)))
    (P : PathMatrix (ActualSlots (Slot N.val)) (ActualSlots (Slot N.val)))
    (o : ActualPathReadRegistry432 O Read)
    (p : ActualPathReadRegistry432 P Read)
    (slotRead : ActualSlots (Slot N.val) → List Read)
    (outRead : SignedSlot (Slot M.val) → List Read)
    (d : ActualPhysicalAssignment key O P)

/-- Literal selected original reads, including sent target's own
structural reads and original actual complete path reads. -/
def actualSelectedColorOrbitOwnerSetJan02 (r : Owner) : Finset Read :=
  actualColorOrbitOwnerReadSetJan02 key own
    (actualOldOwnerFullSlotDecorationReads432 key O P o p slotRead outRead d) r

theorem actualSelectedColorOrbitGlobalReadJan02 (r : Owner) (v : Read)
    (hv : v ∈ actualSelectedColorOrbitOwnerSetJan02 key own O P o p slotRead outRead d r) :
    v ∈ actualPhysicalAssignmentReads432 key O P o p slotRead outRead d := by
  obtain ⟨i,j,hi,hij,hj⟩ :=
    (actualColorOrbitOwnerReadMemJan02 key own
      (actualOldOwnerFullSlotDecorationReads432 key O P o p slotRead outRead d) r v).mp hv
  exact actualOldOwnerFullSlotDecoration_global432 key O P o p slotRead outRead d j v hj

/-- The complete owner read saturation adds no ambient physical query
to the whole selected assignment, though a specific owner's FullRaw
must be recomputed. The original ordered numerical list is untouched. -/
theorem actualSelectedColorOrbitOriginalReadJan02 (v : Read)
    (hOwn : ∀ i : Fin n, ∃ r, own (key i) = some r)
    (hv : v ∈ actualPhysicalAssignmentReads432 key O P o p slotRead outRead d) :
    ∃ r, v ∈ actualSelectedColorOrbitOwnerSetJan02 key own O P o p slotRead outRead d r := by
  unfold actualPhysicalAssignmentReads432 at hv
  obtain ⟨j,hj,hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨r,hr⟩ := hOwn j
  refine ⟨r,?_⟩
  -- Use the exact original own decoration, not a guessed path.
  change v ∈ actualColorOrbitOwnerReadSetJan02 key own
    (actualOldOwnerFullSlotDecorationReads432 key O P o p slotRead outRead d) r
  exact actualColorOrbitOwnerReadContainsJan02 key own
    (actualOldOwnerFullSlotDecorationReads432 key O P o p slotRead outRead d) j r hr v
      (List.mem_append_left _ hv)

end ActualAssignment
end Step17Source.Occupied.Marked
