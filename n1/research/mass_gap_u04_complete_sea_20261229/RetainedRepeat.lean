import XuGap.PairEnergy

/-!
# A repeated label recovers the double-occupation coefficient

Insert the same output line twice as distinct labels. Terms with a
repeated slot vanish. The two ways of filling both slots have equal
squared norms. This gives a finite second difference without division
by a probability or a line norm.
-/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {n : ℕ} (W : Ket (Slot n)) (l : List (Line n))
    (x : Line n) (a : Bra (Slot n))

theorem full_nonneg : 0 ≤ fullSquares W l a := by
  induction l generalizing a with
  | nil => exact Complex.normSq_nonneg _
  | cons y ys ih =>
    exact add_nonneg (add_nonneg (ih _) (add_nonneg (ih _) (ih _))) (ih _)

theorem full_empty_bra : fullSquares W l 0 = 0 := by
  induction l with
  | nil => rw [fullSquares,map_zero,map_zero]
  | cons y ys ih => simp only [fullSquares,map_zero,ih,add_zero]

theorem full_neg : fullSquares W l (-a) = fullSquares W l a := by
  simpa only [neg_one_smul] using
    full_invariant W l a (c := -1) (by rw [map_neg,map_one,neg_mul_neg,one_mul])

theorem complete_first : centered charge x.row (x.put a) = 0 := by
  rw [Line.put_apply,map_smul,centered_anti charge_transpose x.row (partner x.row),
    centered_repeat charge_transpose,map_zero,neg_zero,smul_zero]

theorem complete_partner : centered charge (partner x.row) (x.put a) = 0 := by
  rw [Line.put_apply,map_smul,centered_repeat charge_transpose,smul_zero]

theorem two_slots :
    fullSquares W l (centered charge (partner x.row) (centered charge x.row a)) =
      fullSquares W l (x.put a) := by
  rw [Line.put_apply]
  exact (full_invariant W l _ (c := -x.sign) (by
    rw [map_neg,x.real,neg_mul_neg,x.square])).symm

theorem reversed_slots :
    fullSquares W l (centered charge x.row (centered charge (partner x.row) a)) =
      fullSquares W l (x.put a) := by
  rw [centered_anti charge_transpose,full_neg,two_slots]

theorem duplicate_output :
    fullSquares W (x::x::l) a + fullSquares W l a =
      2 * (fullSquares W (x::l) a + fullSquares W l (x.put a)) := by
  simp only [fullSquares,x.comm_field,complete_first,complete_partner,x.nilpotent,
    centered_repeat charge_transpose,full_empty_bra,two_slots,reversed_slots]
  ring

#print axioms XuGap.OriginalMeasure.Occupied.Mass.full_nonneg
#print axioms XuGap.OriginalMeasure.Occupied.Mass.full_empty_bra
#print axioms XuGap.OriginalMeasure.Occupied.Mass.full_neg
#print axioms XuGap.OriginalMeasure.Occupied.Mass.complete_first
#print axioms XuGap.OriginalMeasure.Occupied.Mass.complete_partner
#print axioms XuGap.OriginalMeasure.Occupied.Mass.two_slots
#print axioms XuGap.OriginalMeasure.Occupied.Mass.reversed_slots
#print axioms XuGap.OriginalMeasure.Occupied.Mass.duplicate_output

end XuGap.OriginalMeasure.Occupied.Mass
