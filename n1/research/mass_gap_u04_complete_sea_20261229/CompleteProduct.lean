import XuGap.PositivePairs

/-!
# Products of signed complete pairs with a mass parameter

The list is a list of occurrences. No independence of rows and
no distinctness of labels is imposed.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {n : ℕ} (s t : ℂ) (l : List (Line n)) (x : Line n) (a : Bra (Slot n))

def insertions (t : ℂ) : List (Line n) → Acting (Slot n)
  | [] => 1
  | y::ys => (1 + t • y.put) * insertions t ys

theorem none : insertions t [] a = a := rfl

theorem step : insertions t (x::l) a =
    insertions t l a + t • x.put (insertions t l a) := rfl

theorem insertions_field (u : Test (Slot n)) :
    insertions t l (centered charge u a) = centered charge u (insertions t l a) := by
  induction l with
  | nil => rfl
  | cons y ys ih => rw [step,step,ih,y.comm_field,map_add,map_smul]

theorem insertions_put :
    insertions t l (x.put a) = x.put (insertions t l a) := by
  induction l with
  | nil => rfl
  | cons y ys ih => rw [step,step,ih,y.comm x,map_add,map_smul]

theorem insertions_add :
    insertions s l (insertions t l a) = insertions (s+t) l a := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    rw [step,step,step,map_add,map_smul,insertions_put,ih,map_add,map_smul,
      y.nilpotent,smul_zero,add_zero,add_smul]
    abel

theorem at_zero : insertions 0 l a = a := by
  induction l with
  | nil => rfl
  | cons y ys ih => rw [step,zero_smul,add_zero,ih]

theorem at_one : insertions 1 l 1 = fill l := by
  induction l with
  | nil => rfl
  | cons y ys ih => rw [step,one_smul,ih,fill_step]

theorem reconstruct : insertions t l (insertions (1-t) l 1) = fill l := by
  rw [insertions_add,add_sub_cancel,at_one]

#print axioms XuGap.OriginalMeasure.Occupied.Mass.insertions
#print axioms XuGap.OriginalMeasure.Occupied.Mass.none
#print axioms XuGap.OriginalMeasure.Occupied.Mass.step
#print axioms XuGap.OriginalMeasure.Occupied.Mass.insertions_field
#print axioms XuGap.OriginalMeasure.Occupied.Mass.insertions_put
#print axioms XuGap.OriginalMeasure.Occupied.Mass.insertions_add
#print axioms XuGap.OriginalMeasure.Occupied.Mass.at_zero
#print axioms XuGap.OriginalMeasure.Occupied.Mass.at_one
#print axioms XuGap.OriginalMeasure.Occupied.Mass.reconstruct

end XuGap.OriginalMeasure.Occupied.Mass
