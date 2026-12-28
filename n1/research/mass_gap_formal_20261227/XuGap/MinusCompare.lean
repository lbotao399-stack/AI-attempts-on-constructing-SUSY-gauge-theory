import XuGap.MinusGram
import XuGap.GramCompare

/-!
# Compare only on the minus subspace
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm ComplexOrder
namespace XuGap

variable {n : ℕ} [NeZero n] {D E : CBlock (FullSlot n)}

local notation "M" => ordinaryMinus n
local notation "opB" => (toEuclideanCLM (𝕜 := ℂ) (n := FullSlot n))

theorem minusGram_pos (D : CBlock (FullSlot n)) : (minusGram D).PosSemidef := by
  have he : star (1-M) * (1-M) = 1-M := by
    rw [star_sub,star_one,minus_self,mul_sub,mul_one,sub_mul,one_mul,
      ordinaryMinus_square,sub_self,sub_zero]
  have hp : (1-M).PosSemidef := by
    rw [← he]
    exact posSemidef_conjTranspose_mul_self _
  exact hp.add (posSemidef_conjTranspose_mul_self _)

theorem minusGram_le (hr : (minusGram E).det ≠ 0)
    (he : ∀ v, opB (spinGrade n) v = -v → ‖opB D v‖ ≤ ‖opB E v‖) :
    ‖(minusGram D).det‖ ≤ ‖(minusGram E).det‖ := by
  apply gram_det_control (minusGram_pos _) (minusGram_pos _) hr
  intro v
  have hs : opB (spinGrade n) (opB M v) = -opB M v := by
    rw [← ContinuousLinearMap.mul_apply, ← map_mul,minus_grade_left,map_neg,
      ContinuousLinearMap.neg_apply]
  rw [minusGram,minusGram,realForm_add,realForm_add,realForm_square,realForm_square,
    map_mul,map_mul,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (he _ hs) 2)

end XuGap

#print axioms XuGap.minusGram_pos
#print axioms XuGap.minusGram_le
