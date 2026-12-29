import XuGap.CompletePhysical
import XuGap.RetainedSlots

/-!
# Passing from unscaled coefficients to the original massive source

Every term loses a nonnegative power of the source scale.
The exponent includes the compulsory degrees already present.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {n : ℕ} [NeZero n] {U : Config n} {β m : ℝ}
    (e : Even n) (ha : gaugeDensity β U ≠ 0) (h0 : 0 ≤ m) (h1 : m ≤ 1)

include h0 h1
omit [NeZero n] in
theorem scale_cap (k : ℕ) : Complex.normSq (rescale m ^ k) ≤ 1 := by
  rw [map_pow,rescale,Complex.normSq_ofReal,Real.mul_self_sqrt (sub_nonneg.mpr h1)]
  exact pow_le_one₀ (sub_nonneg.mpr h1) (sub_le_self _ h0)

include e ha

theorem physical_slot {k : ℕ} {a : Bra (Slot n)} (h : Degree charge k a) :
    Complex.normSq (fieldKet U m a) ≤ Complex.normSq (inserted U m a) := by
  rw [source_rule e ha h0 h1 h,map_mul]
  exact mul_le_of_le_one_left (Complex.normSq_nonneg _) (scale_cap h0 h1 k)

theorem full_cap (l : List (Line n)) {k : ℕ} {a : Bra (Slot n)}
    (h : Degree charge k a) :
    fullSquares (fieldKet U m) l a ≤ fullSquares (inserted U m) l a := by
  induction l generalizing k a with
  | nil => exact physical_slot e ha h0 h1 h
  | cons x xs ih =>
    rw [fullSquares,fullSquares]
    exact add_le_add (add_le_add (ih h)
      (add_le_add (ih (h.next _)) (ih (h.next _)))) (ih (h.extend x))

theorem mixed_cap (l j : List (Line n)) {k : ℕ} {a : Bra (Slot n)}
    (h : Degree charge k a) :
    mixed (fieldKet U m) l j a ≤ mixed (inserted U m) l j a := by
  induction j generalizing k a with
  | nil => exact full_cap e ha h0 h1 l h
  | cons x xs ih =>
    rw [mixed_cons,mixed_cons]
    exact add_le_add (ih (h.next _)) (ih (h.next _))

#print axioms XuGap.OriginalMeasure.Occupied.Mass.scale_cap
#print axioms XuGap.OriginalMeasure.Occupied.Mass.physical_slot
#print axioms XuGap.OriginalMeasure.Occupied.Mass.full_cap
#print axioms XuGap.OriginalMeasure.Occupied.Mass.mixed_cap

end XuGap.OriginalMeasure.Occupied.Mass
