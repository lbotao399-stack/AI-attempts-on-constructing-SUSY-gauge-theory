import XuGap.ChiralDilation

/-!
# Domain and range projections of the chiral pencil

P is the plus projector for the shifted chirality. M is the minus
projector for ordinary chirality. The mass perturbation takes values
in the kernel of M.
-/

noncomputable section
open Matrix
namespace XuGap

variable {n : ℕ} [NeZero n] {D : CBlock (FullSlot n)}

theorem obeysGW.involution (h : obeysGW D) : shiftedChir D * shiftedChir D = 1 := by
  have he : (1 - (2 : ℝ) • D) * shiftedChir D = spinGrade n := by
    rw [show 1 - (2 : ℝ) • D = 1-D-D by module,
      sub_mul, h.right, h.left, mul_sub, mul_one]
    abel
  conv_lhs => lhs; rw [shiftedChir]
  rw [mul_assoc, he, spinGrade_square]

def shiftedPlus (D : CBlock (FullSlot n)) := (1/2 : ℝ) • (1 + shiftedChir D)

def ordinaryMinus (n : ℕ) [NeZero n] :=
  (1/2 : ℝ) • (1 - spinGrade n)

theorem ordinaryMinus_square (n : ℕ) [NeZero n] : ordinaryMinus n * ordinaryMinus n =
    ordinaryMinus n := by
  rw [ordinaryMinus, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, sub_mul, one_mul,
    mul_sub, mul_one, spinGrade_square]
  module

theorem obeysGW.shifted_square (h : obeysGW D) : shiftedPlus D * shiftedPlus D =
    shiftedPlus D := by
  rw [shiftedPlus, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, add_mul, one_mul,
    mul_add, mul_one, h.involution]
  module

theorem obeysGW.transport (h : obeysGW D) : D * shiftedPlus D = ordinaryMinus n * D := by
  rw [shiftedPlus, ordinaryMinus, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    mul_add, mul_one, h.left, sub_mul, one_mul, sub_eq_add_neg]

theorem plusWeight.minus_zero {m : MajoranaPairs n → ℝ} (h : plusWeight m) :
    ordinaryMinus n * pairDiag m = 0 := by
  rw [ordinaryMinus, Algebra.smul_mul_assoc, sub_mul, one_mul,
    ← pairDiag_grade, h, sub_self, smul_zero]

theorem plusWeight.project_pencil {m : MajoranaPairs n → ℝ}
    (h : plusWeight m) (hD : obeysGW D) :
    ordinaryMinus n * pairPencil D m = D * shiftedPlus D := by
  rw [pairPencil, mul_add, ← mul_assoc, h.minus_zero, zero_mul, add_zero, hD.transport]

theorem leftDilation_cancel (n : ℕ) [NeZero n] :
    leftDilation n * (1 + ordinaryMinus n) = (4:ℝ) • 1 := by
  rw [leftDilation, ordinaryMinus, add_mul, Algebra.smul_mul_assoc, one_mul, mul_add, mul_one,
    Algebra.mul_smul_comm, mul_sub, mul_one, spinGrade_square]
  module

theorem obeysGW.right_cancel (h : obeysGW D) :
    rightDilation D * (1 + shiftedPlus D) = (4:ℝ) • 1 := by
  rw [rightDilation, shiftedPlus, sub_mul, Algebra.smul_mul_assoc, one_mul, mul_add, mul_one,
    Algebra.mul_smul_comm, mul_add, mul_one, h.involution]
  module

theorem plusWeight.chiral_kernel {m : MajoranaPairs n → ℝ} (h : plusWeight m)
    (hD : obeysGW D) (hr : (pairPencil D m).det ≠ 0)
    {x : FullSlot n → ℂ} (hx : D *ᵥ x = 0) :
    spinGrade n *ᵥ x = x ∧ shiftedPlus D *ᵥ x = x := by
  have hz : shiftedChir D *ᵥ x = spinGrade n *ᵥ x := by
    rw [shiftedChir, ← mulVec_mulVec, sub_mulVec, one_mulVec, smul_mulVec_assoc,
      hx, smul_zero, sub_zero]
  have he : D *ᵥ (spinGrade n *ᵥ x) = 0 := by
    rw [← hz, mulVec_mulVec, hD.left, neg_mulVec, ← mulVec_mulVec, hx, mulVec_zero, neg_zero]
  have hg : spinGrade n *ᵥ x = x := by
    by_contra hne
    apply hr
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨spinGrade n *ᵥ x - x, sub_ne_zero.mpr hne, ?_⟩
    have hzero : D *ᵥ (spinGrade n *ᵥ x - x) = 0 := by rw [mulVec_sub, he, hx, sub_zero]
    rw [pairPencil, add_mulVec, hzero, zero_add, ← mulVec_mulVec,
      sub_mulVec, one_mulVec, hzero, sub_zero, mulVec_sub, mulVec_mulVec, h, sub_self]
  refine ⟨hg,?_⟩
  rw [shiftedPlus, smul_mulVec_assoc, add_mulVec, one_mulVec, hz, hg]
  module

end XuGap

#print axioms XuGap.obeysGW.involution
#print axioms XuGap.ordinaryMinus_square
#print axioms XuGap.obeysGW.shifted_square
#print axioms XuGap.obeysGW.transport
#print axioms XuGap.plusWeight.minus_zero
#print axioms XuGap.plusWeight.project_pencil
#print axioms XuGap.leftDilation_cancel
#print axioms XuGap.obeysGW.right_cancel
#print axioms XuGap.plusWeight.chiral_kernel
