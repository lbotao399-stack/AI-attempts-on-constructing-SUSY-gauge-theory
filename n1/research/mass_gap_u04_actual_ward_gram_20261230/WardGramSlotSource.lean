import XuGap.WardGramOneSite
import XuGap.WardGramCells

/-!
# A fixed-lattice source for the power profile

Only single-column quantities are tested. The scale condition
uses the original physical side na and the given number of cells.
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.WardGram

variable (β m a : ℝ) (r : ℕ)

def SlotSource (n : ℕ) [NeZero n] (C : ℝ) : Prop :=
  ∀ y : ℝ, 0 < y → y ≤ 1 → ∀ j,
    (∫ U : Config n, pointResponse β m (a*y^r) j U ∂linkMeasure n) ≤
      C * a^4 * y * comparison β m 4 (a*y^r) n

theorem slot_profile {n : ℕ} [NeZero n] (ha : 0 < a)
    {C L : ℝ} (hc : 0 ≤ C) (cells : ℕ) (hside : ((n:ℝ)*a)^4 ≤ L*cells)
    (h : SlotSource β m a r n C) :
    PowerProfile β m 4 a r n (96*C*L*cells) := by
  intro y hy hy'
  apply (per_slot _ _ _ (mul_pos ha (pow_pos hy _)) a y C (h y hy hy')).trans
  apply mul_le_mul_of_nonneg_right _ (comparison_nonneg _ _ _ _)
  apply mul_le_mul_of_nonneg_right _ hy.le
  rw [mul_assoc (96*C) L]
  exact mul_le_mul_of_nonneg_left hside (by positivity)

#print axioms XuGap.WardGram.SlotSource
#print axioms XuGap.WardGram.slot_profile

end XuGap.WardGram
