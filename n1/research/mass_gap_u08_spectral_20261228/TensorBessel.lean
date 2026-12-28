import XuGap.UnitHeightRow
import XuGap.CoordinateWords

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Bessel's inequality after every other marked slot has been resolved

The projected direction is always in the first slot. The order of
the remaining original coordinates is unchanged.
-/

variable {n : ℕ} [NeZero n] {U : Config n} {β : ℝ}

theorem tensor_bessel (ha : gaugeDensity β U ≠ 0) (S : Finset ℝ) (x : Test (Slot n))
    (W : Ket (Slot n)) (k : ℕ) (l : List (Test (Slot n))) :
    ∑ s ∈ S, tensorPower (front W (unitDirection (x ᵥ* atom U s))) k l ≤
      tensorPower W (k+1) l := by
  unfold tensorPower
  rw [coordinate_exchange k S (fun s p =>
    Complex.normSq (front W (unitDirection (x ᵥ* atom U s)) (letters (p ++ l)))),
    coordinate_step]
  apply coordinate_mono
  intro p
  simp only [front_read,List.cons_append]
  simp only [first_read W (p ++ l) (unitDirection _)]
  have h := direction_bessel ha S x (response W (p ++ l))
  refine h.trans_eq ?_
  rw [rowPower]
  apply sum_congr rfl
  intro i _
  rfl

theorem tensor_mixed (ha : gaugeDensity β U ≠ 0) (S : Finset ℝ) (x : Test (Slot n))
    (W : Ket (Slot n)) (k : ℕ) (l : List (Test (Slot n))) :
    ∑ s ∈ S, rowLength (x ᵥ* atom U s) *
      Real.sqrt (tensorPower (front W (unitDirection (x ᵥ* atom U s))) k l) ≤
      rowLength x * Real.sqrt (tensorPower W (k+1) l) := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt S (fun s => rowLength (x ᵥ* atom U s))
    (fun s => Real.sqrt (tensorPower (front W (unitDirection (x ᵥ* atom U s))) k l))).trans ?_
  simp only [rowLength_sq,Real.sq_sqrt (tensorPower_nn _ _ _)]
  exact mul_le_mul (Real.sqrt_le_sqrt (spectral_bessel ha S x))
    (Real.sqrt_le_sqrt (tensor_bessel ha S x W k l)) (Real.sqrt_nonneg _) (rowLength_nn _)

#print axioms XuGap.OriginalMeasure.Occupied.tensor_bessel
#print axioms XuGap.OriginalMeasure.Occupied.tensor_mixed

end XuGap.OriginalMeasure.Occupied
