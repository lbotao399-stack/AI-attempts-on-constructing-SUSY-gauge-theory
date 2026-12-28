import XuGap.CoordinateWords

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The last original coordinate before the spectator word
-/

variable {I : Type} [Fintype I] [DecidableEq I]

theorem coordinate_tail (k : ℕ) (F : List (Test I) → ℝ) :
    coordinateSum (k+1) F = ∑ i : I, coordinateSum k (fun p => F (p ++ [unitRow i])) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    rw [coordinateSum]
    refine Eq.trans (sum_congr rfl (fun i _ => ih (fun p => F (unitRow i :: p)))) ?_
    rw [sum_comm]
    rfl

theorem tensor_tail (W : Ket I) (k : ℕ) (l : List (Test I)) :
    tensorPower W (k+1) l = ∑ i : I, tensorPower W k (unitRow i :: l) := by
  unfold tensorPower
  rw [coordinate_tail]
  simp only [List.append_assoc,List.singleton_append]

theorem tensor_at_zero (W : Ket I) (l : List (Test I)) :
    tensorPower W 0 l = Complex.normSq (W (letters l)) := rfl

theorem tensor_norm_zero (W : Ket I) (l : List (Test I)) :
    Real.sqrt (tensorPower W 0 l) = ‖W (letters l)‖ := by
  rw [tensor_at_zero,Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

#print axioms XuGap.OriginalMeasure.Occupied.coordinate_tail
#print axioms XuGap.OriginalMeasure.Occupied.tensor_tail
#print axioms XuGap.OriginalMeasure.Occupied.tensor_at_zero
#print axioms XuGap.OriginalMeasure.Occupied.tensor_norm_zero

end XuGap.OriginalMeasure.Occupied
