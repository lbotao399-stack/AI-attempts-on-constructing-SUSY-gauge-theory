import XuGap.RetainedRows
import XuGap.RetainedSlots
import Mathlib.Analysis.Complex.Basic

/-!
# Scalar measurability of every retained occupation
-/

noncomputable section
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {Ω J K : Type} [MeasurableSpace Ω] {n : ℕ}
    {W : Ω → Ket (Slot n)} {g : Ω → ℝ}
    (hw : LimitedKet (fun w => (g w : ℂ) • W w))
    {y : Ω → J → Line n} (hy : ∀ i, RegularLine (fun w => y w i))
    {x : Ω → K → Line n} (hx : ∀ i, RegularLine (fun w => x w i))
    (l : List J) (j : List K) {a : Ω → Bra (Slot n)}
include hw hy

theorem measurable_full (ha : Tame a) :
    Measurable (fun w => g w ^ 2 * fullSquares (W w) (l.map (y w)) (a w)) := by
  induction l generalizing a with
  | nil =>
    have h := Complex.continuous_normSq.measurable.comp (ha _ hw).1
    simpa only [Function.comp_def,LinearMap.smul_apply,smul_eq_mul,map_mul,Complex.normSq_ofReal,
      sq,List.map_nil,fullSquares] using h
  | cons i is ih =>
    simp only [List.map_cons,fullSquares,mul_add]
    exact ((ih ha).add ((ih (ha.first (hy i))).add (ih (ha.second (hy i))))).add
      (ih (ha.both (hy i)))

include hx

theorem measurable_mixed (ha : Tame a) :
    Measurable (fun w => g w ^ 2 * mixed (W w) (l.map (y w)) (j.map (x w)) (a w)) := by
  induction j generalizing a with
  | nil => exact measurable_full hw hy l ha
  | cons i is ih =>
    simp only [List.map_cons,mixed_cons,mul_add]
    exact (ih (ha.first (hx i))).add (ih (ha.second (hx i)))

theorem measurable_vector (hg : ∀ w, 0 ≤ g w) :
    Measurable (fun w => g w * √(mixed (W w) (l.map (y w)) (j.map (x w)) 1)) := by
  have h := Real.continuous_sqrt.measurable.comp (measurable_mixed hw hy hx l j (tame_fixed 1))
  simpa only [Function.comp_def,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (hg _)] using h

#print axioms XuGap.OriginalMeasure.Occupied.Mass.measurable_full
#print axioms XuGap.OriginalMeasure.Occupied.Mass.measurable_mixed
#print axioms XuGap.OriginalMeasure.Occupied.Mass.measurable_vector

end XuGap.OriginalMeasure.Occupied.Mass
