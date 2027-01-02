import ActualOldInheritedChosenBasisProvenance432

/-! Actual unmarked external split chain has exactly one possible
choice at the original numbered role length. Noncanonical choices
contribute zero to the original signed and positive coefficient
recurrences; no zero test selects the physical roster. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualThreeListArgumentMatrices948 XuGap.ActualExteriorCoefficientRead851
open Step17Source.Occupied.HardTwo XuGap.ActualWickOrderedRecords851
open scoped BigOperators
variable {N : ℕ+} {Mark : Type} [Fintype Mark] [LinearOrder Mark]
local instance : NeZero N.val := ⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis" => Finset (SignedSlot (Slot N.val))
local notation "Ext" => OldInheritedExt432 N.val

def actualUnmarkedMarkChainJan02 (n : ℕ) :
    List (Finset Mark × Finset Mark) :=
  List.replicate n (∅,∅)

private theorem emptyUnionBothJan02 {I J : Finset Mark} (h : I ∪ J = ∅) :
    I = ∅ ∧ J = ∅ := by
  have hI : I ⊆ (∅ : Finset Mark) := by
    rw [←h]
    exact Finset.subset_union_left
  have hJ : J ⊆ (∅ : Finset Mark) := by
    rw [←h]
    exact Finset.subset_union_right
  exact ⟨by simpa using hI,by simpa using hJ⟩

/-- This is a statement about the literal coefficient recurrence, not
an admissibility predicate on numerical nonzero. It proves that the
correct unmarked source can be enumerated with the single empty split
chain while retaining every numbered zero-leg role. -/
theorem actualUnmarkedChosenProvenanceSupportJan02 (odd : Mark → Bool)
    (w : List (Finset Mark → Ext))
    (cs : List (Finset Mark × Finset Mark)) (A : Basis)
    (bs : List (Basis × Basis))
    (hn : actualOldInheritedChosenProvenance432 odd w ∅ cs A bs ≠ 0) :
    cs = actualUnmarkedMarkChainJan02 (Mark:=Mark) w.length ∧
      bs.length = w.length := by
  classical
  induction w generalizing cs A bs with
  | nil =>
    cases cs <;> cases bs <;>
      simp_all [actualOldInheritedChosenProvenance432,actualUnmarkedMarkChainJan02]
  | cons F w ih =>
    cases cs with
    | nil =>
      simp [actualOldInheritedChosenProvenance432] at hn
    | cons ij cs =>
      cases bs with
      | nil =>
        simp [actualOldInheritedChosenProvenance432] at hn
      | cons bc bs =>
        rcases ij with ⟨I,J⟩
        rcases bc with ⟨B,C⟩
        have hx : Disjoint I J ∧ I ∪ J = ∅ := by
          by_contra h
          exact hn (by simp [actualOldInheritedChosenProvenance432,h])
        obtain ⟨rfl,rfl⟩ := emptyUnionBothJan02 hx.2
        have htail : actualOldInheritedChosenProvenance432 odd w ∅ cs C bs ≠ 0 := by
          intro hz
          exact hn (by simp [actualOldInheritedChosenProvenance432,hz])
        obtain ⟨hc,hb⟩ := ih cs C bs htail
        simp [actualUnmarkedMarkChainJan02,hc,hb]

/-- Positive absolute provenance price has the same exact structural
support, even before any signed cancellation. -/
theorem actualUnmarkedChosenPriceSupportJan02
    (p : List (Finset Mark → Basis → ℝ))
    (cs : List (Finset Mark × Finset Mark)) (A : Basis)
    (bs : List (Basis × Basis))
    (hn : actualOldInheritedChosenProvenancePrice432 p ∅ cs A bs ≠ 0) :
    cs = actualUnmarkedMarkChainJan02 (Mark:=Mark) p.length ∧
      bs.length = p.length := by
  classical
  induction p generalizing cs A bs with
  | nil =>
    cases cs <;> cases bs <;>
      simp_all [actualOldInheritedChosenProvenancePrice432,actualUnmarkedMarkChainJan02]
  | cons F p ih =>
    cases cs with
    | nil =>
      simp [actualOldInheritedChosenProvenancePrice432] at hn
    | cons ij cs =>
      cases bs with
      | nil =>
        simp [actualOldInheritedChosenProvenancePrice432] at hn
      | cons bc bs =>
        rcases ij with ⟨I,J⟩
        rcases bc with ⟨B,C⟩
        have hx : Disjoint I J ∧ I ∪ J = ∅ := by
          by_contra h
          exact hn (by simp [actualOldInheritedChosenProvenancePrice432,h])
        obtain ⟨rfl,rfl⟩ := emptyUnionBothJan02 hx.2
        have htail : actualOldInheritedChosenProvenancePrice432 p ∅ cs C bs ≠ 0 := by
          intro hz
          exact hn (by simp [actualOldInheritedChosenProvenancePrice432,hz])
        obtain ⟨hc,hb⟩ := ih cs C bs htail
        simp [actualUnmarkedMarkChainJan02,hc,hb]

theorem actualUnmarkedChosenProvenanceOtherZeroJan02 (odd : Mark → Bool)
    (w : List (Finset Mark → Ext))
    (cs : List (Finset Mark × Finset Mark)) (A : Basis)
    (bs : List (Basis × Basis))
    (h : cs ≠ actualUnmarkedMarkChainJan02 (Mark:=Mark) w.length) :
    actualOldInheritedChosenProvenance432 odd w ∅ cs A bs = 0 := by
  by_contra hn
  exact h (actualUnmarkedChosenProvenanceSupportJan02 odd w cs A bs hn).1

theorem actualUnmarkedChosenPriceOtherZeroJan02
    (p : List (Finset Mark → Basis → ℝ))
    (cs : List (Finset Mark × Finset Mark)) (A : Basis)
    (bs : List (Basis × Basis))
    (h : cs ≠ actualUnmarkedMarkChainJan02 (Mark:=Mark) p.length) :
    actualOldInheritedChosenProvenancePrice432 p ∅ cs A bs = 0 := by
  by_contra hn
  exact h (actualUnmarkedChosenPriceSupportJan02 p cs A bs hn).1

end Step17Source.Occupied.Marked
