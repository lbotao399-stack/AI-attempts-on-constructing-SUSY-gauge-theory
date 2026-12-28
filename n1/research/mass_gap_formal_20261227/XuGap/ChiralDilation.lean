import XuGap.PairDressing
import XuGap.LineCharge

/-!
# A dyadic chiral change of variables without dividing by a vacuum

Every plus-only mass profile has the same left and right factors
under halving. Apply the determinant identity directly to singular
pencils as well as regular ones.
-/

noncomputable section
open Matrix
open scoped Kronecker
namespace XuGap

variable {n : ℕ} [NeZero n] {D : CBlock (FullSlot n)}

def shiftedChir (D : CBlock (FullSlot n)) :=
  spinGrade n * (1 - (2 : ℝ) • D)

def obeysGW (D : CBlock (FullSlot n)) : Prop :=
  D * spinGrade n + spinGrade n * D = (2 : ℝ) • (D * spinGrade n * D)

theorem obeysGW.left (h : obeysGW D) :
    D * shiftedChir D = -(spinGrade n * D) := by
  rw [shiftedChir, ← mul_assoc, mul_sub, mul_one, Algebra.mul_smul_comm, ← h]
  abel

theorem obeysGW.right (h : obeysGW D) :
    (1-D) * shiftedChir D = spinGrade n * (1-D) := by
  rw [sub_mul, one_mul, h.left, shiftedChir, mul_sub, mul_one,
    Algebra.mul_smul_comm, mul_sub, mul_one]
  module

def plusWeight (m : MajoranaPairs n → ℝ) : Prop := pairDiag m * spinGrade n = pairDiag m

theorem pairBit_plus {p : MajoranaPairs n} (hp : p.1.2 = 0) : plusWeight (pairBit p) := by
  rcases p with ⟨⟨x,h⟩,c⟩
  change h = 0 at hp
  subst h
  unfold plusWeight
  ext ⟨⟨a,s⟩,y,d⟩ ⟨⟨b,t⟩,z,e⟩
  rw [pairDiag, diagonal_mul]
  fin_cases a <;> fin_cases b <;>
    simp [spinGrade, liftSpin, boxChir, sigmaZ, kronecker_apply, Matrix.one_apply,
      pairLabel, pairBit, diagonal_apply, Prod.mk.injEq, ite_and]
  split_ifs <;> simp_all

theorem plusWeight.add {m r : MajoranaPairs n → ℝ} (h : plusWeight m) (k : plusWeight r) :
    plusWeight (m+r) := by
  rw [plusWeight, pairDiag_add, add_mul, h, k]

theorem plusWeight.scale {m : MajoranaPairs n → ℝ} (h : plusWeight m) (t : ℝ) :
    plusWeight (t • m) := by
  rw [plusWeight, pairDiag_scale, Algebra.smul_mul_assoc, h]

def leftDilation (n : ℕ) [NeZero n] : CBlock (FullSlot n) := (3 : ℝ) • 1 + spinGrade n

def rightDilation (D : CBlock (FullSlot n)) := (3 : ℝ) • (1 : CBlock (FullSlot n)) - shiftedChir D

theorem leftDilation_regular (n : ℕ) [NeZero n] : (leftDilation n).det ≠ 0 := by
  have he : leftDilation n * ((3 : ℝ) • 1 - spinGrade n) = (8 : ℝ) • (1 : CBlock (FullSlot n)) := by
    rw [leftDilation, add_mul, mul_sub, mul_sub, spinGrade_square, Algebra.smul_mul_assoc,
      one_mul, Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm, mul_one]
    module
  have h := congrArg det he
  rw [det_mul, ← Complex.coe_smul (8 : ℝ), det_smul, det_one, mul_one] at h
  apply left_ne_zero_of_mul (b := ((3 : ℝ) • (1 : CBlock (FullSlot n)) - spinGrade n).det)
  rw [h]
  exact pow_ne_zero _ (by norm_num)

theorem pairPencil_dilation (h : obeysGW D) {m : MajoranaPairs n → ℝ} (hm : plusWeight m) :
    pairPencil D m * rightDilation D =
      leftDilation n * pairPencil D ((1/2 : ℝ) • m) := by
  have hq : spinGrade n * pairDiag m = pairDiag m := (pairDiag_grade m).symm.trans hm
  rw [pairPencil, pairPencil, leftDilation, rightDilation, pairDiag_scale, mul_sub,
    Algebra.mul_smul_comm, mul_one, add_mul, h.left, mul_assoc, h.right,
    ← mul_assoc (pairDiag m) (spinGrade n), hm, add_mul, Algebra.smul_mul_assoc, one_mul,
    mul_add, ← mul_assoc (spinGrade n), Algebra.mul_smul_comm, hq, Algebra.smul_mul_assoc]
  module

theorem pairPencil_det_half (h : obeysGW D) {m : MajoranaPairs n → ℝ} (hm : plusWeight m) :
    (pairPencil D m).det * (rightDilation D).det =
      (leftDilation n).det * (pairPencil D ((1/2 : ℝ) • m)).det := by
  rw [← det_mul, ← det_mul, pairPencil_dilation h hm]

end XuGap

#print axioms XuGap.obeysGW.left
#print axioms XuGap.obeysGW.right
#print axioms XuGap.pairBit_plus
#print axioms XuGap.plusWeight.add
#print axioms XuGap.plusWeight.scale
#print axioms XuGap.leftDilation_regular
#print axioms XuGap.pairPencil_dilation
#print axioms XuGap.pairPencil_det_half
