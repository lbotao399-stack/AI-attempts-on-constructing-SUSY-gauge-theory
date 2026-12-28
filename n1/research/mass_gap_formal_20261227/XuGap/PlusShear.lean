import XuGap.KernelFill

/-!
# Removing the off-diagonal part of the filled inverse

On the plus block of any regular GW matrix the inverse equals one.
After left multiplication by a plus source the residual term is
a shear with determinant one.
-/

noncomputable section
open Matrix
namespace XuGap

variable {n : ℕ} [NeZero n] {B M X : CBlock (FullSlot n)}

theorem obeysGW.inv_odd (h : obeysGW B) (hr : B.det ≠ 0) :
    spinGrade n * (B⁻¹ - 1) = -((B⁻¹ - 1) * spinGrade n) := by
  have hi := isUnit_iff_ne_zero.mpr hr
  have he := congrArg (fun A => B⁻¹ * A * B⁻¹) h
  change B⁻¹ * (B * spinGrade n + spinGrade n * B) * B⁻¹ =
    B⁻¹ * ((2 : ℝ) • (B * spinGrade n * B)) * B⁻¹ at he
  rw [mul_add, ← mul_assoc, nonsing_inv_mul _ hi, one_mul, add_mul,
    mul_assoc B⁻¹ (spinGrade n * B), mul_assoc, mul_nonsing_inv _ hi, mul_one,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← mul_assoc B⁻¹ (B * spinGrade n),
    ← mul_assoc B⁻¹ B, nonsing_inv_mul _ hi, one_mul, mul_assoc, mul_nonsing_inv _ hi,
    mul_one] at he
  rw [mul_sub, sub_mul, mul_one, one_mul, ← add_eq_zero_iff_eq_neg]
  rw [show spinGrade n * B⁻¹ - spinGrade n + (B⁻¹ * spinGrade n - spinGrade n) =
    spinGrade n * B⁻¹ + B⁻¹ * spinGrade n - (2:ℝ) • spinGrade n by module, he, sub_self]

theorem odd_kills_plus (ht : X * spinGrade n = -X) (hm : spinGrade n * M = M) :
    X * M = 0 := by
  have he : -(X*M) = X*M := by rw [← neg_mul, ← ht, mul_assoc, hm]
  ext i j
  have hv := congrArg (fun A : CBlock (FullSlot n) => A i j) he
  change -(X*M) i j = (X*M) i j at hv
  rw [zero_apply]
  linear_combination (-1/2) * hv

theorem plus_shear_det (ht : X * spinGrade n = -X) (hl : spinGrade n * X = X) :
    (1 + X).det = 1 := by
  let P := (1/2 : ℝ) • (1 + spinGrade n)
  have h₁ : P * X = X := by
    unfold P
    rw [Algebra.smul_mul_assoc, add_mul, one_mul, hl]
    module
  have h₂ : X * P = 0 := by
    unfold P
    rw [Algebra.mul_smul_comm, mul_add, mul_one, ht, add_neg_cancel, smul_zero]
  rw [← h₁, det_one_add_mul_comm, h₂, add_zero, det_one]

end XuGap

#print axioms XuGap.obeysGW.inv_odd
#print axioms XuGap.odd_kills_plus
#print axioms XuGap.plus_shear_det
