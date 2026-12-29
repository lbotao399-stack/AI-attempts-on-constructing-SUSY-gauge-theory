import XuGap.CompleteDegree
import XuGap.CompleteProduct
import XuGap.AuxiliaryShift

/-!
# A complete pair adds two centered slots

The normalization uses the ordered top form of the actual regulator.
It gives one at all masses, independently of rank.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {n : ℕ} {k : ℕ} {a : Bra (Slot n)} (l : List (Line n))

theorem Degree.extend (h : Degree charge k a) (x : Line n) :
    Degree charge (k+2) (x.put a) := by
  rw [Line.put_apply]
  exact ((h.next x.row).next (partner x.row)).scale _

theorem degree_paired : Degree charge (2*l.length) (pairedBra l) := by
  induction l with
  | nil =>
    rw [List.length_nil,mul_zero]
    exact .unit
  | cons x xs ih =>
    rw [List.length_cons,mul_add,mul_one,pairedBra_cons]
    exact ih.extend _

theorem degree_visit (f : List (Test (Slot n))) :
    Degree charge f.length (visit charge f 1) := by
  induction f using List.reverseRecOn with
  | nil => exact .unit
  | append_singleton xs x ih =>
    rw [visit_last,List.length_append,List.length_singleton]
    exact ih.next _

attribute [local instance] slot_nonzero
variable [NeZero n]

theorem massive_top (U : Config n) (m : ℝ) (e : Even n) :
    fieldKet U m (fill (chargeBasis n)) = 1 := by
  rw [chargeBasis_fill,field_read]
  change orderedWord _ _ (orderedMatrix (majoranaMatrix U m))
    (orderRows (packedRows n (slotCount n))) = 1
  rw [ordered_packed]
  have d : initialRows (packed n) (slotCount n) = fun j => basisRow (packed n j) := by
    funext i
    rw [initialRows,posAt_index]
  rw [d,top_word,packed_sign e]

#print axioms XuGap.OriginalMeasure.Occupied.Mass.Degree.extend
#print axioms XuGap.OriginalMeasure.Occupied.Mass.degree_paired
#print axioms XuGap.OriginalMeasure.Occupied.Mass.degree_visit
#print axioms XuGap.OriginalMeasure.Occupied.Mass.massive_top

end XuGap.OriginalMeasure.Occupied.Mass
