import XuGap.PackedRows
import XuGap.PairInsertion

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Sum over paired subsets of the original occurrence basis

Include one line per pair in the finite charge frame. Each line is
either omitted or inserted with its signed centered field order.
The resulting bra is exactly the original ordered top form.
-/

variable {n : ℕ} [NeZero n]

def frameList (n : ℕ) [NeZero n] : ℕ → List (Line n)
  | 0 => []
  | r+1 => coordinate (labelAt n (r+r)) :: frameList n r

theorem frame_length (r : ℕ) : (frameList n r).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [frameList,List.length_cons,ih]

theorem frame_fill (r : ℕ) (h : r+r ≤ slotCount n) :
    fill (frameList n r) = blade (packedRows n (r+r)) := by
  induction r with
  | zero => exact (blade_nil _).symm
  | succ r ih =>
    have e : r.succ + r.succ = r+r+2 := by omega
    rw [frameList,fill_step,ih (by omega),e,packed_blade]
    apply fresh_pair _ _ (row_pair _ ⟨r,rfl⟩ (by omega))
    · exact remove_disjoint _ _ (orthogonal_packed _ _ le_rfl (by omega))
    · exact remove_disjoint _ _ (orthogonal_packed _ _ (by omega) (by omega))

def chargeBasis (n : ℕ) [NeZero n] : List (Line n) := frameList n (slotCount n / 2)

theorem chargeBasis_length : 2 * (chargeBasis n).length = slotCount n := by
  rw [chargeBasis,frame_length]
  have e := slot_even n
  rw [Nat.even_iff] at e
  omega

theorem chargeBasis_fill : fill (chargeBasis n) = blade (packedRows n (slotCount n)) := by
  have e := slot_even n
  rw [Nat.even_iff] at e
  have d : slotCount n / 2 + slotCount n / 2 = slotCount n := by omega
  rw [chargeBasis,frame_fill _ d.le,d]

theorem normalized_fill (U : Config n) (e : Even n) :
    original U (fill (chargeBasis n)) = 1 := by
  rw [chargeBasis_fill,packed_top U e]

#print axioms XuGap.OriginalMeasure.Occupied.frame_length
#print axioms XuGap.OriginalMeasure.Occupied.frame_fill
#print axioms XuGap.OriginalMeasure.Occupied.chargeBasis_length
#print axioms XuGap.OriginalMeasure.Occupied.chargeBasis_fill
#print axioms XuGap.OriginalMeasure.Occupied.normalized_fill

end XuGap.OriginalMeasure.Occupied
