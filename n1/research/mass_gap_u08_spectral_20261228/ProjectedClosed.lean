import XuGap.PairIntegration

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Borel witnesses for finite-dimensional spectral data

Project closed polynomial systems from sigma-compact spaces. The
auxiliary inverse witnesses can be unbounded near changes of rank.
-/

theorem image_closed_measurable {X Y : Type} [TopologicalSpace X] [SigmaCompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {F : X → Y} (hf : Continuous F) {S : Set X} (hs : IsClosed S) :
    MeasurableSet (F '' S) := by
  obtain ⟨K,hk,he⟩ :=
    (isSigmaCompact_univ.of_isClosed_subset hs (Set.subset_univ _)).image hf
  rw [← he]
  exact MeasurableSet.iUnion fun i => (hk i).measurableSet

theorem closed_witness {X Y : Type} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SigmaCompactSpace X]
    [TopologicalSpace Y] [SigmaCompactSpace Y] {P : X → Y → Prop}
    (h : IsClosed {z : X × Y | P z.1 z.2}) :
    MeasurableSet {x | ∃ y, P x y} := by
  have e : {x | ∃ y, P x y} = Prod.fst '' {z : X × Y | P z.1 z.2} := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨y,p⟩
      exact ⟨(x,y),p,rfl⟩
    · rintro ⟨⟨a,b⟩,p,rfl⟩
      exact ⟨b,p⟩
  rw [e]
  exact image_closed_measurable continuous_fst h

abbrev Entries (I : Type) := I → I → ℂ

variable {I : Type}

def blockOf (A : Entries I) : Matrix I I ℂ := A

def entriesOf (A : Matrix I I ℂ) : Entries I := A

theorem continuous_block : Continuous (blockOf (I := I)) :=
  continuous_id (X := Entries I)

theorem continuous_entries : Continuous (entriesOf (I := I)) :=
  continuous_id (X := Matrix I I ℂ)

theorem block_retract (A : Matrix I I ℂ) : blockOf (entriesOf A) = A := rfl

theorem entries_retract (A : Entries I) : entriesOf (blockOf A) = A := rfl

#print axioms XuGap.OriginalMeasure.Occupied.image_closed_measurable
#print axioms XuGap.OriginalMeasure.Occupied.closed_witness
#print axioms XuGap.OriginalMeasure.Occupied.continuous_block
#print axioms XuGap.OriginalMeasure.Occupied.continuous_entries
#print axioms XuGap.OriginalMeasure.Occupied.block_retract
#print axioms XuGap.OriginalMeasure.Occupied.entries_retract

end XuGap.OriginalMeasure.Occupied
