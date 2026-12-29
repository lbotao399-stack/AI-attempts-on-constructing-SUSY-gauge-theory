import XuGap.RetainedRepeat

/-!
# A mixed list of compulsory single inputs and optional paired outputs

The inner sum keeps all four occupations at each output occurrence.
Each single input is summed over its two partners.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {n : ℕ} (W : Ket (Slot n)) (l : List (Line n))

def mixed : List (Line n) → Bra (Slot n) → ℝ
  | [], a => fullSquares W l a
  | x::xs, a => mixed xs (centered charge x.row a) +
      mixed xs (centered charge (partner x.row) a)

variable (j : List (Line n)) (a : Bra (Slot n)) (x : Line n)

theorem mixed_nil : mixed W l [] a = fullSquares W l a := rfl

theorem mixed_cons : mixed W l (x::j) a =
    mixed W l j (centered charge x.row a) +
    mixed W l j (centered charge (partner x.row) a) := rfl

theorem mixed_nonneg : 0 ≤ mixed W l j a := by
  induction j generalizing a with
  | nil => exact full_nonneg W l a
  | cons y ys ih => exact add_nonneg (ih _) (ih _)

theorem no_output : mixed W [] j a = squares W j a := by
  induction j generalizing a with
  | nil => rfl
  | cons y ys ih => rw [mixed_cons,squares,ih,ih]

theorem separate :
    mixed W (x::l) j a = mixed W l j a +
      mixed W l (j++[x]) a + mixed W l j (x.put a) := by
  induction j generalizing a with
  | nil => rfl
  | cons y ys ih =>
    rw [List.cons_append,mixed_cons,mixed_cons,mixed_cons,mixed_cons,ih,ih,
      x.comm_field,x.comm_field]
    abel

theorem full_lower : Complex.normSq (W a) ≤ fullSquares W l a := by
  induction l with
  | nil => exact le_rfl
  | cons y ys ih =>
    rw [fullSquares]
    exact ih.trans (le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (add_nonneg (full_nonneg _ _ _) (full_nonneg _ _ _)))
      (full_nonneg _ _ _))

#print axioms XuGap.OriginalMeasure.Occupied.Mass.mixed
#print axioms XuGap.OriginalMeasure.Occupied.Mass.mixed_nil
#print axioms XuGap.OriginalMeasure.Occupied.Mass.mixed_cons
#print axioms XuGap.OriginalMeasure.Occupied.Mass.mixed_nonneg
#print axioms XuGap.OriginalMeasure.Occupied.Mass.no_output
#print axioms XuGap.OriginalMeasure.Occupied.Mass.separate
#print axioms XuGap.OriginalMeasure.Occupied.Mass.full_lower

end XuGap.OriginalMeasure.Occupied.Mass
