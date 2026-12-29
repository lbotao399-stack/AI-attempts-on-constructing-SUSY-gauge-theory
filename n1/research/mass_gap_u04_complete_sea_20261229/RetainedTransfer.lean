import XuGap.RetainedSlots
import XuGap.CompleteProduct

/-!
# Transfer a complete mass product between bra and ket
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {n : ℕ} (W : Ket (Slot n)) (s : ℂ)
    (p l j : List (Line n)) (a : Bra (Slot n))

theorem full_transfer :
    fullSquares W l (insertions s p a) = fullSquares (W.comp (insertions s p)) l a := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [fullSquares,fullSquares,← insertions_field,← insertions_field,← insertions_put,
      ih,ih,ih,ih]

theorem mixed_transfer :
    mixed W l j (insertions s p a) = mixed (W.comp (insertions s p)) l j a := by
  induction j generalizing a with
  | nil => exact full_transfer W s p l a
  | cons x xs ih =>
    rw [mixed_cons,mixed_cons,← insertions_field,← insertions_field,ih,ih]

#print axioms XuGap.OriginalMeasure.Occupied.Mass.full_transfer
#print axioms XuGap.OriginalMeasure.Occupied.Mass.mixed_transfer

end XuGap.OriginalMeasure.Occupied.Mass
