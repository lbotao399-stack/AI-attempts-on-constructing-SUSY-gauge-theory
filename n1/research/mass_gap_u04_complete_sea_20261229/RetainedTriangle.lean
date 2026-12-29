import XuGap.RetainedSlots
import XuGap.RetainedRoots
import Mathlib.Analysis.Complex.Basic

/-!
# Triangle inequality and scaling for the retained coefficient vector
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {n : ℕ} (W : Ket (Slot n)) (l j : List (Line n))
    (a b : Bra (Slot n)) (t : ℝ)

theorem full_scale :
    fullSquares W l ((t:ℂ) • a) = t^2 * fullSquares W l a := by
  induction l generalizing a with
  | nil =>
    rw [fullSquares,fullSquares,map_smul,smul_eq_mul,map_mul,Complex.normSq_ofReal,sq]
  | cons x xs ih => simp only [fullSquares,map_smul,ih,mul_add]

theorem mixed_scale :
    mixed W l j ((t:ℂ) • a) = t^2 * mixed W l j a := by
  induction j generalizing a with
  | nil => exact full_scale W l a t
  | cons x xs ih => rw [mixed_cons,mixed_cons,map_smul,map_smul,ih,ih,mul_add]

theorem full_sum :
    √(fullSquares W l (a+b)) ≤ √(fullSquares W l a) + √(fullSquares W l b) := by
  induction l generalizing a b with
  | nil =>
    simp only [fullSquares,map_add,Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
    exact norm_add_le _ _
  | cons x xs ih =>
    simp only [fullSquares,map_add]
    apply root_triangle
    · exact add_nonneg (full_nonneg _ _ _) (add_nonneg (full_nonneg _ _ _) (full_nonneg _ _ _))
    · exact full_nonneg _ _ _
    · exact add_nonneg (full_nonneg _ _ _) (add_nonneg (full_nonneg _ _ _) (full_nonneg _ _ _))
    · exact full_nonneg _ _ _
    · exact root_triangle (full_nonneg _ _ _) (add_nonneg (full_nonneg _ _ _) (full_nonneg _ _ _))
        (full_nonneg _ _ _) (add_nonneg (full_nonneg _ _ _) (full_nonneg _ _ _))
        (ih _ _) (root_triangle (full_nonneg _ _ _) (full_nonneg _ _ _)
          (full_nonneg _ _ _) (full_nonneg _ _ _) (ih _ _) (ih _ _))
    · exact ih _ _

theorem mixed_sum :
    √(mixed W l j (a+b)) ≤ √(mixed W l j a) + √(mixed W l j b) := by
  induction j generalizing a b with
  | nil => exact full_sum W l a b
  | cons x xs ih =>
    simp only [mixed_cons,map_add]
    exact root_triangle (mixed_nonneg _ _ _ _) (mixed_nonneg _ _ _ _)
      (mixed_nonneg _ _ _ _) (mixed_nonneg _ _ _ _) (ih _ _) (ih _ _)

theorem mixed_step {s : ℝ} (hs : 0 ≤ s) :
    √(mixed W l j (a + (s:ℂ) • b)) ≤ √(mixed W l j a) + s * √(mixed W l j b) := by
  have h := mixed_sum W l j a ((s:ℂ) • b)
  rwa [mixed_scale,Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq hs] at h

#print axioms XuGap.OriginalMeasure.Occupied.Mass.full_scale
#print axioms XuGap.OriginalMeasure.Occupied.Mass.mixed_scale
#print axioms XuGap.OriginalMeasure.Occupied.Mass.full_sum
#print axioms XuGap.OriginalMeasure.Occupied.Mass.mixed_sum
#print axioms XuGap.OriginalMeasure.Occupied.Mass.mixed_step

end XuGap.OriginalMeasure.Occupied.Mass
