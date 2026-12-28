import XuGap.SpectralWords
import XuGap.TensorBessel

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Multi-row spectral variation without a power of the number of heights

Each marked row is projected against the same operator. The
right hand side is the length product times the Hilbert–Schmidt
norm of the actual response tensor with its spectators unchanged.
-/

variable {n : ℕ} [NeZero n] {U : Config n} {β : ℝ}

theorem tensor_variation (ha : gaugeDensity β U ≠ 0) (S : Finset ℝ)
    (l xs : List (Test (Slot n))) (W : Ket (Slot n)) :
    spectralWords U S l xs W ≤ lengthProduct xs * Real.sqrt (tensorPower W xs.length l) := by
  induction xs generalizing W with
  | nil =>
    simp only [spectralWords,lengthProduct,List.map_nil,List.prod_nil,one_mul,List.length_nil,
      tensorPower,coordinateSum,List.nil_append,Complex.normSq_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
    exact le_rfl
  | cons x xs ih =>
    rw [spectral_step,List.length_cons,show lengthProduct (x::xs) =
      rowLength x * lengthProduct xs from rfl,mul_comm (rowLength x),mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (tensor_mixed ha S x W xs.length l)
      (lengthProduct_nn xs))
    rw [mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [mul_left_comm (lengthProduct xs)]
    exact mul_le_mul_of_nonneg_left (ih _) (rowLength_nn _)

theorem single_subcase (U : Config n) (S : Finset ℝ) (l : List (Test (Slot n)))
    (x : Test (Slot n)) (W : Ket (Slot n)) :
    spectralWords U S l [x] W = ∑ s ∈ S, ‖W (letters ((x ᵥ* atom U s) :: l))‖ := by
  simp only [spectralWords,front_read]

theorem two_subcase (U : Config n) (S : Finset ℝ) (l : List (Test (Slot n)))
    (x y : Test (Slot n)) (W : Ket (Slot n)) :
    spectralWords U S l [x,y] W =
      ∑ s ∈ S, ∑ t ∈ S, ‖W (letters ((x ᵥ* atom U s) :: (y ᵥ* atom U t) :: l))‖ := by
  simp only [spectralWords,front_read]

#print axioms XuGap.OriginalMeasure.Occupied.tensor_variation
#print axioms XuGap.OriginalMeasure.Occupied.single_subcase
#print axioms XuGap.OriginalMeasure.Occupied.two_subcase

end XuGap.OriginalMeasure.Occupied
