import LatticeGap.ActualTerminalForcedOccurrenceRead948

/-! Original forced packing vs selected nonempty occurrence + unmarked
complement. These finite set identities do not assume any nonzero
unmarked coefficient; original marked alternatives keep their IDs. -/
noncomputable section
namespace LatticeGap.ActualTerminalForcedOccurrenceRead948
variable {ι Γ : Type*} [DecidableEq ι] [DecidableEq Γ]

def regularPart (parent : ι → Option Γ) (T : Finset ι) : Finset ι :=
  T.filter fun e => parent e = none

def forcedPart (parent : ι → Option Γ) (T : Finset ι) : Finset ι :=
  T.filter fun e => parent e ≠ none

omit [DecidableEq ι] in
theorem mem_markedParents (parent : ι → Option Γ) (T : Finset ι) (g : Γ) :
    g ∈ markedParents parent T ↔ ∃ e ∈ T, parent e = some g := by
  unfold markedParents
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨e,he,hg⟩
    refine ⟨e,he,?_⟩
    cases h : parent e with
    | none => simp [h] at hg
    | some b =>
      have eq : g = b := by simpa [h] using hg
      simpa [h] using eq.symm
  · rintro ⟨e,he,hg⟩
    exact ⟨e,he,by simp [hg]⟩

theorem parts_union (parent : ι → Option Γ) (T : Finset ι) :
    regularPart parent T ∪ forcedPart parent T = T := by
  ext e
  by_cases h : parent e = none <;> simp [regularPart,forcedPart,h]

omit [DecidableEq ι] in
theorem parent_forcedPart (parent : ι → Option Γ) (T : Finset ι) :
    markedParents parent (forcedPart parent T) = markedParents parent T := by
  ext g
  rw [mem_markedParents,mem_markedParents]
  constructor
  · rintro ⟨e,he,h⟩
    exact ⟨e,(Finset.mem_filter.mp he).1,h⟩
  · rintro ⟨e,he,h⟩
    exact ⟨e,Finset.mem_filter.mpr ⟨he,by simp [h]⟩,h⟩

/- Recompose selected parent packing, then delete the MARKED parents
to recover exactly the original complementary unmarked packing. -/
omit [DecidableEq ι] in
theorem selected_recover_complement (parent : ι → Option Γ) (T : Finset ι)
    (U : Finset Γ) (h : Disjoint (markedParents parent T) U) :
    (markedParents parent T ∪ U) \ markedParents parent (forcedPart parent T) = U := by
  rw [parent_forcedPart]
  ext g
  constructor
  · intro hg
    rcases Finset.mem_sdiff.mp hg with ⟨ha,hn⟩
    exact (Finset.mem_union.mp ha).resolve_left hn
  · intro hg
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hg,
      fun ht => Finset.disjoint_left.mp h ht hg⟩

/-- Recompose the two actual marked classes from original choices.
The original forced packing G is not required to have a nonzero
marker-free coefficient at any selected parent. -/
theorem original_recover_classes (parent : ι → Option Γ)
    (A M : Finset ι) (G : Finset Γ)
    (ha : ∀ e ∈ A, parent e = none)
    (hm : ∀ e ∈ M, parent e ≠ none)
    (hG : markedParents parent M ⊆ G) :
    regularPart parent (A∪M) = A ∧ forcedPart parent (A∪M) = M ∧
      markedParents parent (A∪M) ∪ (G \ markedParents parent M) = G := by
  have hA : regularPart parent (A∪M) = A := by
    ext e
    constructor
    · intro h
      rcases Finset.mem_filter.mp h with ⟨he,hp⟩
      rcases Finset.mem_union.mp he with ha'|hm'
      · exact ha'
      · exact False.elim (hm e hm' hp)
    · intro h
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ h,ha e h⟩
  have hM : forcedPart parent (A∪M) = M := by
    ext e
    constructor
    · intro h
      rcases Finset.mem_filter.mp h with ⟨he,hp⟩
      rcases Finset.mem_union.mp he with ha'|hm'
      · exact False.elim (hp (ha e ha'))
      · exact hm'
    · intro h
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ h,hm e h⟩
  refine ⟨hA,hM,?_⟩
  have hP := parent_forcedPart parent (A∪M)
  rw [hM] at hP
  rw [← hP,Finset.union_sdiff_of_subset hG]

#print axioms LatticeGap.ActualTerminalForcedOccurrenceRead948.parts_union
#print axioms LatticeGap.ActualTerminalForcedOccurrenceRead948.parent_forcedPart
#print axioms LatticeGap.ActualTerminalForcedOccurrenceRead948.selected_recover_complement
#print axioms LatticeGap.ActualTerminalForcedOccurrenceRead948.original_recover_classes
end LatticeGap.ActualTerminalForcedOccurrenceRead948
