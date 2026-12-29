import XuGap.RetainedSlots
import Mathlib.Analysis.Complex.Basic

/-!
# Weighted coefficient norms on a fixed list of rows
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {Ω : Type} [TopologicalSpace Ω] {n : ℕ}
    (g : Ω → ℝ) (W : Ω → Ket (Slot n))
    (hw : ∀ a, Continuous (fun w => (g w : ℂ) * W w a))
    (l j : List (Line n)) (a : Bra (Slot n))
include hw

theorem full_continuous :
    Continuous (fun w => g w ^ 2 * fullSquares (W w) l a) := by
  induction l generalizing a with
  | nil =>
    simpa only [Function.comp_def,map_mul,Complex.normSq_ofReal,sq,fullSquares] using
      Complex.continuous_normSq.comp (hw a)
  | cons x xs ih =>
    simp only [fullSquares,mul_add]
    exact ((ih _).add ((ih _).add (ih _))).add (ih _)

theorem mixed_continuous :
    Continuous (fun w => g w ^ 2 * mixed (W w) l j a) := by
  induction j generalizing a with
  | nil => exact full_continuous g W hw l a
  | cons x xs ih =>
    simp only [mixed_cons,mul_add]
    exact (ih _).add (ih _)

theorem reading_continuous (hg : ∀ w, 0 ≤ g w) :
    Continuous (fun w => g w * √(mixed (W w) l j a)) := by
  have ht := Real.continuous_sqrt.comp (mixed_continuous g W hw l j a)
  simpa only [Function.comp_def,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (hg _)] using ht

#print axioms XuGap.OriginalMeasure.Occupied.Mass.full_continuous
#print axioms XuGap.OriginalMeasure.Occupied.Mass.mixed_continuous
#print axioms XuGap.OriginalMeasure.Occupied.Mass.reading_continuous

end XuGap.OriginalMeasure.Occupied.Mass
