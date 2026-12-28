import XuGap.CoordinateWords
import XuGap.UnitHeightRow

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Product-grid variation at arbitrary source degree

The recursion sums over every ordered tuple of heights with
replacement. The provenance of each original row remains fixed.
-/

variable {I : Type}

def lengthProduct [Fintype I] (xs : List (Test I)) : ℝ :=
  (xs.map rowLength).prod

theorem lengthProduct_nn [Fintype I] (xs : List (Test I)) : 0 ≤ lengthProduct xs := by
  induction xs with
  | nil => exact zero_le_one
  | cons x xs ih => exact mul_nonneg (rowLength_nn x) ih

theorem front_scale (W : Ket I) (x : Test I) (c : ℂ) :
    front (c • W) x = c • front W x := rfl

theorem front_scale_row (W : Ket I) (x : Test I) (c : ℂ) :
    front W (c • x) = c • front W x := by
  apply LinearMap.ext
  intro a
  change W (gen (c • x) * a) = c • W (gen x * a)
  rw [gen,gen,map_smul,Algebra.smul_mul_assoc,map_smul]

theorem front_normalize [Fintype I] (W : Ket I) (x : Test I) :
    front W x = (rowLength x : ℂ) • front W (unitDirection x) := by
  rw [← front_scale_row,direction_restore]

variable {n : ℕ} [NeZero n]

def spectralWords (U : Config n) (S : Finset ℝ) (l : List (Test (Slot n))) :
    List (Test (Slot n)) → Ket (Slot n) → ℝ
  | [], W => ‖W (letters l)‖
  | x::xs, W => ∑ s ∈ S, spectralWords U S l xs (front W (x ᵥ* atom U s))

theorem spectralWords_nn (U : Config n) (S : Finset ℝ) (l xs : List (Test (Slot n)))
    (W : Ket (Slot n)) : 0 ≤ spectralWords U S l xs W := by
  induction xs generalizing W with
  | nil => exact norm_nonneg _
  | cons x xs ih =>
    rw [spectralWords]
    exact sum_nonneg fun _ _ => ih _

theorem spectralWords_scale (U : Config n) (S : Finset ℝ) (l xs : List (Test (Slot n)))
    (W : Ket (Slot n)) (c : ℂ) :
    spectralWords U S l xs (c • W) = ‖c‖ * spectralWords U S l xs W := by
  induction xs generalizing W with
  | nil =>
    rw [spectralWords,spectralWords,LinearMap.smul_apply,smul_eq_mul,norm_mul]
  | cons x xs ih =>
    simp only [spectralWords,front_scale,ih,mul_sum]

theorem spectral_step (U : Config n) (S : Finset ℝ) (l xs : List (Test (Slot n)))
    (x : Test (Slot n)) (W : Ket (Slot n)) :
    spectralWords U S l (x::xs) W = ∑ s ∈ S,
      rowLength (x ᵥ* atom U s) *
        spectralWords U S l xs (front W (unitDirection (x ᵥ* atom U s))) := by
  rw [spectralWords]
  refine sum_congr rfl fun s _ => ?_
  rw [front_normalize W (x ᵥ* atom U s),spectralWords_scale,Complex.norm_real,
    Real.norm_of_nonneg (rowLength_nn _)]

#print axioms XuGap.OriginalMeasure.Occupied.lengthProduct_nn
#print axioms XuGap.OriginalMeasure.Occupied.front_scale
#print axioms XuGap.OriginalMeasure.Occupied.front_scale_row
#print axioms XuGap.OriginalMeasure.Occupied.front_normalize
#print axioms XuGap.OriginalMeasure.Occupied.spectralWords_nn
#print axioms XuGap.OriginalMeasure.Occupied.spectralWords_scale
#print axioms XuGap.OriginalMeasure.Occupied.spectral_step

end XuGap.OriginalMeasure.Occupied
