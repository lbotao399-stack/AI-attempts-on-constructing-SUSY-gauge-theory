import TargetProductReadings.Covering

/-! Translating a single test through a period multiplies its covering read by the field sign. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

theorem move_move (d : ℝ) (m n : Winding) (y : Space) :
    moveBy d m (moveBy d n y) = moveBy d (n+m) y := by
  ext i
  simp only [moveBy,WithLp.ofLp_toLp,Pi.add_apply,Int.cast_add,mul_add,add_assoc]

theorem parity_shift (l : Paper.Field) (n m : Winding) :
    paritySign l (n+m) * paritySign l m = paritySign l n := by
  have h : paritySign l m * paritySign l m = 1 := by
    classical
    by_cases hl : l.fermionic
    · simp only [paritySign,if_pos hl,← mul_zpow,neg_mul_neg,one_mul,one_zpow]
    · simp [paritySign,hl]
  rw [sign_add,mul_assoc,h,mul_one]

theorem shift_read (d : ℝ) (l : Paper.Field) (f : Space → ℂ) (m : Winding) (y : Space) :
    coverRead d l (fun z => f (moveBy d m z)) y = paritySign l m * coverRead d l f y := by
  unfold coverRead
  rw [← tsum_mul_left,← (Equiv.addRight m).tsum_eq
    (fun n => paritySign l m * (paritySign l n * f (moveBy d n y)))]
  apply tsum_congr
  intro n
  dsimp only
  rw [move_move,show (Equiv.addRight m) n = n+m from rfl,← mul_assoc,mul_comm (paritySign l m),parity_shift]

theorem sign_block {Z : Matrix Paper.Field Paper.Field ℂ}
    (h : ∀ i j, ¬ (i.fermionic ↔ j.fermionic) → Z i j = 0)
    (i j : Paper.Field) (n : Winding) :
    paritySign i n * Z i j = paritySign j n * Z i j := by
  classical
  by_cases he : i.fermionic ↔ j.fermionic
  · simp only [paritySign,he]
  · rw [h i j he,mul_zero,mul_zero]

end
end TargetReconstruction.UniformOrder
