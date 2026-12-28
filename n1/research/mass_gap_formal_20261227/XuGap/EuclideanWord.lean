import XuGap.EuclideanInsert
import XuGap.BufferClock

/-!
# Spectator words at discrete Euclidean times

The empty letter advances the time by one step. Each ordinary letter
inserts a field between two steps. Spatial positions and field labels
are unrestricted, and products retain their given order.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H Λ ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (Z : ContinuumSector J Λ ι)

abbrev EuclideanLetter (ι : Type*) := Option (ι × {x : Momentum // x 0 = 0})

def ContinuumSector.letter : EuclideanLetter ι → H →L[ℂ] H
  | none => J.buffer
  | some (i,x) => euclideanInsert (Z.fields.form i) x.val

def ContinuumSector.euclideanWord : List (EuclideanLetter ι) → H
  | [] => Z.fields.vacuum
  | c :: l => Z.letter c (ContinuumSector.euclideanWord l)

def ContinuumSector.euclideanHull :=
  (Submodule.span ℂ (range Z.euclideanWord)).topologicalClosure

theorem ContinuumSector.euclidean_closed : IsClosed (Z.euclideanHull : Set H) :=
  isClosed_closure

theorem ContinuumSector.letter_stable (c : EuclideanLetter ι) :
    StableMap Z.euclideanHull (Z.letter c) := by
  let T := Submodule.span ℂ (range Z.euclideanWord)
  have hh : MapsTo (Z.letter c) (T : Set H) T := by
    intro x hx
    change x ∈ Submodule.span ℂ (range Z.euclideanWord) at hx
    change Z.letter c x ∈ T
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l,rfl⟩ := hx
      exact Submodule.subset_span ⟨c :: l,rfl⟩
    | zero => rw [map_zero]; exact T.zero_mem
    | add _ _ _ _ h g => rw [map_add]; exact T.add_mem h g
    | smul _ _ _ h => rw [map_smul]; exact T.smul_mem _ h
  exact fun _ hx => hh.closure (Z.letter c).continuous hx

theorem ContinuumSector.buffer_stable : StableMap Z.euclideanHull J.buffer :=
  Z.letter_stable none

theorem ContinuumSector.empty_mem : (Z.fields.vacuum : H) ∈ Z.euclideanHull :=
  subset_closure (show (Z.fields.vacuum : H) ∈ Submodule.span ℂ (range Z.euclideanWord)
    from Submodule.subset_span ⟨[],rfl⟩)

#print axioms XuGap.ContinuumSector.euclidean_closed
#print axioms XuGap.ContinuumSector.letter_stable
#print axioms XuGap.ContinuumSector.buffer_stable
#print axioms XuGap.ContinuumSector.empty_mem

end XuGap
