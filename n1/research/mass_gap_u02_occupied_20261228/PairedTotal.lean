import XuGap.PairInsertion
import XuGap.PairAssignments

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Subset expansion of a linear reading of the filled bra
-/

variable {n : ℕ}

def pairingTotal (P : List (Line n) → ℝ) (l : List (Line n)) : ℝ :=
  assign l (fun a _ => P a)

theorem fill_total (l : List (Line n)) (W : Ket (Slot n)) :
    (W (fill l)).re = pairingTotal (fun a => (W (pairedBra a)).re) l := by
  induction l generalizing W with
  | nil => rfl
  | cons x l ih =>
    rw [fill_step,map_add,Complex.add_re,add_comm,ih]
    conv_rhs => rw [pairingTotal,assign_cons]
    have h := ih (W.comp x.put)
    exact congrArg (fun z : ℝ => z + pairingTotal (fun a => (W (pairedBra a)).re) l) h

theorem total_nonneg (P : List (Line n) → ℝ) (l : List (Line n)) (c : ℝ)
    (h : ∀ a, 0 ≤ P a * c) : 0 ≤ pairingTotal P l * c := by
  induction l generalizing P with
  | nil => exact h []
  | cons x l ih =>
    rw [pairingTotal, assign_cons,add_mul]
    exact add_nonneg (ih (fun a => P (x::a)) (fun a => h _)) (ih P h)

theorem total_compare (P : List (Line n) → ℝ) (l : List (Line n))
    (hn : pairingTotal P l = 1) (h : ∀ a b, 0 ≤ P a * P b) (b : List (Line n)) :
    0 ≤ P b := by
  simpa only [hn,one_mul] using total_nonneg P l (P b) (fun a => h a b)

#print axioms XuGap.OriginalMeasure.Occupied.fill_total
#print axioms XuGap.OriginalMeasure.Occupied.total_nonneg
#print axioms XuGap.OriginalMeasure.Occupied.total_compare

end XuGap.OriginalMeasure.Occupied
