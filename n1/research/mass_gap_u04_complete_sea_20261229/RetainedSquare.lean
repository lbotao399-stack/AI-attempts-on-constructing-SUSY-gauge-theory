import XuGap.RetainedRepeat
import XuGap.RetainedMoment

/-!
# Insert arbitrary compulsory complete lines in the norm identity

By induction, the second difference at a repeated output label
extracts the coefficient with both slots compulsory. The argument
works at zero empty coefficient and with dependent output rows.
-/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {n : ℕ} [NeZero n] {U : Config n} {β : ℝ}
    (e : Even n) (ha : gaugeDensity β U ≠ 0)
include e ha

theorem unit_square (l : List (Line n)) :
    fullSquares (original U) l 1 = (optional U l [])^2 := by
  apply Complex.ofReal_injective
  have h := actual_unit_pairs e ha l.reverse
  rw [List.reverse_reverse,fill_perm (List.reverse_perm _)] at h
  rw [h,Complex.ofReal_pow,optional_fill _ e ha,sq]

theorem fixed_square (l a : List (Line n)) :
    fullSquares (original U) l (pairedBra a) = (optional U l a)^2 := by
  induction a generalizing l with
  | nil => exact unit_square e ha _
  | cons x a ih =>
    have h := duplicate_output (original U) l x (pairedBra a)
    rw [ih (x::x::l),ih l,ih (x::l),optional_step,optional_step,optional_step,
      (optional_rules U l).twice,add_zero] at h
    rw [pairedBra_cons]
    linarith

theorem mate_square (l : List (Line n)) {a b : Bra (Slot n)} (h : Mates a b) :
    fullSquares (original U) l a = fullSquares (original U) l b := by
  induction l generalizing a b with
  | nil => rw [fullSquares,fullSquares,h.evaluate e ha,Complex.normSq_conj]
  | cons x xs ih =>
    rw [fullSquares,fullSquares,ih h,ih (h.center x.row),ih (h.other x.row),
      full_neg,ih (h.pair x),add_comm (fullSquares _ _ (centered _ (partner _) _))]

theorem fixed_single (l a : List (Line n)) (x : Line n) :
    fullSquares (original U) l (centered charge x.row (pairedBra a)) =
      optional U l a * optional U l (x::a) := by
  have h := fixed_square e ha (x::l) a
  have hp := fixed_square e ha l (x::a)
  rw [pairedBra_cons] at hp
  rw [fullSquares,optional_step,fixed_square e ha,hp,
    ← mate_square e ha l ((pairedBra_mates a).center x.row)] at h
  linarith

#print axioms XuGap.OriginalMeasure.Occupied.Mass.unit_square
#print axioms XuGap.OriginalMeasure.Occupied.Mass.fixed_square
#print axioms XuGap.OriginalMeasure.Occupied.Mass.mate_square
#print axioms XuGap.OriginalMeasure.Occupied.Mass.fixed_single

end XuGap.OriginalMeasure.Occupied.Mass
