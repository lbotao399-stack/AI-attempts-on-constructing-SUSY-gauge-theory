import XuGap.GradeNormal

/-!
# From a minus-spin estimate to a bound on the whole range

No spectral projections, eigenvalue multiplicities or near-zero
pairing assumptions are needed. The norm loss is linear in the
given inverse bound.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace XuGap

variable {n : ℕ} [NeZero n] {D : CBlock (FullSlot n)} {C : ℝ}

local notation "opB" => (toEuclideanCLM (𝕜 := ℂ) (n := FullSlot n))

structure minusFloor (D : CBlock (FullSlot n)) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  lower : ∀ v, opB (spinGrade n) v = -v → ‖v‖ ≤ C * ‖opB D v‖

theorem minusFloor.difference (m : minusFloor D C) (h : chargedOverlap D)
    (v : SpinSpace (FullSlot n)) :
    ‖v - opB (spinGrade n) v‖ ≤ C * (2 * ‖opB D v‖) := by
  have hh : opB (spinGrade n) (v - opB (spinGrade n) v) = -(v - opB (spinGrade n) v) := by
    rw [map_sub, ← ContinuousLinearMap.mul_apply, ← map_mul, spinGrade_square, map_one,
      ContinuousLinearMap.one_apply, neg_sub]
  apply (m.lower _ hh).trans
  apply mul_le_mul_of_nonneg_left _ m.nonneg
  rw [map_sub,two_mul]
  exact (norm_sub_le _ _).trans_eq (by rw [h.grade_norm])

theorem minusFloor.pure (m : minusFloor D C) (h : chargedOverlap D)
    (v : FullSlot n → ℂ) (hv : D *ᵥ v = 0) : spinGrade n *ᵥ v = v := by
  let e := EuclideanSpace.equiv (FullSlot n) ℂ
  let w := e.symm v
  have hw : opB D w = 0 := congrArg e.symm hv
  have he := m.difference h w
  rw [hw,norm_zero,mul_zero,mul_zero] at he
  have hz := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))
  exact congrArg e hz.symm

theorem minusFloor.second (m : minusFloor D C) (h : chargedOverlap D)
    (v : SpinSpace (FullSlot n)) :
    ‖opB D (v - opB (spinGrade n) v)‖ ≤ C * (2 * ‖opB D (opB D v)‖) := by
  let w := v - opB (spinGrade n) v
  have hh : opB (spinGrade n) w = -w := by
    unfold w
    rw [map_sub, ← ContinuousLinearMap.mul_apply, ← map_mul, spinGrade_square, map_one,
      ContinuousLinearMap.one_apply, neg_sub]
  have hj : ‖opB (star D * D) w‖ ≤ 2 * ‖opB D (opB D v)‖ := by
    unfold w
    rw [map_sub, ← ContinuousLinearMap.mul_apply, ← map_mul, h.square_grade,
      map_mul (opB) (spinGrade n) (star D * D), ContinuousLinearMap.mul_apply,two_mul]
    exact (norm_sub_le _ _).trans_eq (by rw [spin_unitary_isometry (grade_unit n),h.square_norm])
  by_cases he : opB D w = 0
  · change ‖opB D w‖ ≤ _
    rw [he, norm_zero]
    exact mul_nonneg m.nonneg (by positivity)
  have ha := (square_bound D w).trans (mul_le_mul (m.lower _ hh) hj
    (norm_nonneg _) (mul_nonneg m.nonneg (norm_nonneg _)))
  apply (mul_le_mul_iff_of_pos_left (norm_pos_iff.mpr he)).mp
  rw [sq,mul_comm C,mul_assoc] at ha
  exact ha

end XuGap

#print axioms XuGap.minusFloor.difference
#print axioms XuGap.minusFloor.pure
#print axioms XuGap.minusFloor.second
