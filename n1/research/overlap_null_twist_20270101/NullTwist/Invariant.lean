import NullTwist.Turning
import NullTwist.Vanishing

/-! The annihilator of an invariant spectator space is invariant. The test in each slot retains its original location and profile. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
open LatticeDag.FieldNodes LatticeDag.Xi PairedWords
open LatticeGap.Xi
open OrderedIndex
open LatticeDag.OneMap LatticeDag.Symmetry
namespace NullTwist

variable {tr : Trajectory} {A : Submodule ℂ Fam} {x : Fam}

def Stable (A : Submodule ℂ Fam) : Prop :=
  ∀ F ∈ A, familyQuarter F ∈ A

theorem turn_update {k : ℕ} (G : Fin k → Fam) (j : Fin k) (x : Fam) :
    (fun l => familyQuarter (update G j x l)) =
    update (fun l => familyQuarter (G l)) j (familyQuarter x) := by
  funext l
  by_cases h : l = j
  · subst l; simp
  · simp only [update_of_ne h]

theorem stable_radical (h : Stable A) : Stable (radical tr A) := by
  intro x hx k f G j hf hg
  let H := fun l => familyQuarter (familyQuarter (familyQuarter (G l)))
  have a : ∀ l, H l ∈ A := fun l => h _ (h _ (h _ (hg l)))
  refine (test tr A hx j hf a).congr fun i N => ?_
  rw [← moment_turn,turn_update]
  simp only [H,turn_four]

theorem radical_iff (h : Stable A) :
    familyQuarter x ∈ radical tr A ↔ x ∈ radical tr A := by
  refine ⟨fun hx => ?_,stable_radical h _⟩
  have t := stable_radical (tr := tr) h
  simpa only [turn_four] using t _ (t _ (t _ hx))

theorem parity_radical (h : Stable A) :
    fpar x ∈ radical tr A ↔ x ∈ radical tr A := by
  rw [← family_square,radical_iff h,radical_iff h]

end NullTwist

#print axioms NullTwist.turn_update
#print axioms NullTwist.stable_radical
#print axioms NullTwist.radical_iff
#print axioms NullTwist.parity_radical
