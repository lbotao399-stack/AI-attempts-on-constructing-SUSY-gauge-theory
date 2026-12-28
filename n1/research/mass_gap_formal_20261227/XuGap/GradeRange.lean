import XuGap.MinusFloor
import XuGap.GradeKernel

/-!
# The opposite-chirality estimate controls the full reduced inverse

Split twice the image into its minus difference, the image
of the source minus difference, and twice the graded energy.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace XuGap

variable {n : ℕ} [NeZero n] {D K : CBlock (FullSlot n)} {C : ℝ}

local notation "opB" => (toEuclideanCLM (𝕜 := ℂ) (n := FullSlot n))

theorem chargedOverlap.range_split (h : chargedOverlap D) (v : SpinSpace (FullSlot n)) :
    opB D v + opB D v =
    (opB D v - opB (spinGrade n) (opB D v)) + opB D (v - opB (spinGrade n) v) +
    (opB (spinGrade n) (opB (star D * D) v) + opB (spinGrade n) (opB (star D * D) v)) := by
  have he := congrArg (fun A => opB A v) h.gw
  have hh : D * spinGrade n * D = spinGrade n * (star D * D) := by
    rw [← h.grade_adjoint,mul_assoc]
  change opB (D * spinGrade n + spinGrade n * D) v =
    opB ((2:ℝ) • (D * spinGrade n * D)) v at he
  rw [hh,two_smul,map_add,map_add,map_mul (opB) D (spinGrade n),map_mul (opB) (spinGrade n) D,
    map_mul (opB) (spinGrade n) (star D * D),
    ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply] at he
  rw [map_sub, ← he]
  abel

theorem minusFloor.range (m : minusFloor D C) (h : chargedOverlap D)
    (v : SpinSpace (FullSlot n)) :
    ‖opB D v‖ ≤ (1+2*C) * ‖opB D (opB D v)‖ := by
  have he := congrArg norm (h.range_split v)
  rw [← two_smul ℝ, norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at he
  have ha := le_trans he.le (norm_add_le _ _)
  have hb := ha.trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
  rw [spin_unitary_isometry (grade_unit n), h.square_norm] at hb
  linarith only [hb,m.difference h (opB D v), m.second h v]

theorem minusFloor.distance (m : minusFloor D C) (h : chargedOverlap D)
    (k : plusKernel D K) (v : SpinSpace (FullSlot n)) :
    ‖v - opB K v‖ ≤ (1+2*C) * ‖opB D v‖ := by
  have he := m.range h (opB (D+K)⁻¹ v)
  have hh : opB D (opB (D+K)⁻¹ v) = v - opB K v := by
    rw [← ContinuousLinearMap.mul_apply,← map_mul,k.complement h,map_sub,map_one]
    rfl
  rw [hh, map_sub, ← ContinuousLinearMap.mul_apply (opB D) (opB K), ← map_mul, k.null,
    map_zero, ContinuousLinearMap.zero_apply, sub_zero] at he
  exact he

end XuGap

#print axioms XuGap.chargedOverlap.range_split
#print axioms XuGap.minusFloor.range
#print axioms XuGap.minusFloor.distance
