import XuGap.RetainedSingle
import XuGap.RetainedOriginal

/-!
# One additional output coordinate in a paired frame

Multiplication by its first exterior variable keeps the coefficients
with empty first slot. These are the empty and partner-only sectors
of the pair, with every remaining output occupation retained.
-/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {n : ℕ} (p l : List (Line n)) (x : Line n)

def emptyFirst (W : Ket (Slot n)) :=
  fullSquares W l 1 + fullSquares W l (centered charge (partner x.row) 1)

theorem product_mates (m : ℝ) :
    Mates (insertions (m:ℂ) p 1) (insertions (m:ℂ) p 1) := by
  induction p with
  | nil => exact Mates.unit
  | cons y ys ih =>
    have h := (ih.pair y).smul (m:ℂ)
    rw [Complex.conj_ofReal] at h
    rw [step]
    exact ih.add h

variable [NeZero n] {U : Config n} {m β : ℝ}
    (e : Even n) (ha : gaugeDensity β U ≠ 0)
include e ha

theorem equal_slots (m : ℝ) :
    fullSquares (inserted U m) l (centered charge x.row 1) =
      fullSquares (inserted U m) l (centered charge (partner x.row) 1) := by
  have h := mate_square e ha l ((product_mates (chargeBasis n) m).center x.row)
  rw [← insertions_field,← insertions_field,full_transfer,full_transfer] at h
  exact h

variable (h0 : 0 ≤ m)
include h0

theorem partner_bound :
    fullSquares (inserted U m) l (centered charge (partner x.row) 1) ≤
      complete U m (chargeBasis n) l [] * complete U m (chargeBasis n) l [x] := by
  have h := single_square e ha h0 (chargeBasis n) l [] x
  rw [pairedBra,full_transfer] at h
  rw [← equal_slots l x e ha m]
  exact h

theorem direction_bound :
    emptyFirst l x (inserted U m) ≤
      complete U m (chargeBasis n) (x::l) [] * complete U m (chargeBasis n) l [] := by
  have h := (Real.sqrt_le_iff.mp (retained_norm e ha h0 l)).2
  rw [sq] at h
  rw [emptyFirst,complete_out,add_mul]
  exact add_le_add h ((partner_bound l x e ha h0).trans_eq (mul_comm _ _))

theorem physical_direction (h1 : m ≤ 1) :
    emptyFirst l x (fieldKet U m) ≤
      complete U m (chargeBasis n) (x::l) [] * complete U m (chargeBasis n) l [] := by
  apply le_trans _ (direction_bound l x e ha h0)
  exact add_le_add (full_cap e ha h0 h1 l Degree.unit)
    (full_cap e ha h0 h1 l (Degree.unit.next _))

#print axioms XuGap.OriginalMeasure.Occupied.Mass.emptyFirst
#print axioms XuGap.OriginalMeasure.Occupied.Mass.product_mates
#print axioms XuGap.OriginalMeasure.Occupied.Mass.equal_slots
#print axioms XuGap.OriginalMeasure.Occupied.Mass.partner_bound
#print axioms XuGap.OriginalMeasure.Occupied.Mass.direction_bound
#print axioms XuGap.OriginalMeasure.Occupied.Mass.physical_direction

end XuGap.OriginalMeasure.Occupied.Mass
