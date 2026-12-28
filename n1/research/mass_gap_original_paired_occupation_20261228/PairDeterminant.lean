import XuGap.PencilCalibration

/-!
# Determinant associated with the positive square root

A lower column shear and a lower row shear preserve determinant.
They eliminate the second copy without any invertibility condition.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem pairPencil_shears (C D Z : CBlock I) :
    let T : CBlock (I ⊕ I) := fromBlocks 1 0 (-D) 1
    let S : CBlock (I ⊕ I) := fromBlocks 1 0 (-1) 1
    S * (pairPencil C D Z * T) =
      fromBlocks (C * (D + Z * (1-D))) (C * Z) 0 (-C) := by
  dsimp only
  simp only [pairPencil,fromBlocks_multiply,mul_one,one_mul,zero_mul,mul_zero,
    add_zero,zero_add,mul_neg,neg_mul,add_mul,neg_neg,mul_add,mul_sub,
    Matrix.mul_assoc,sub_eq_add_neg]
  ext i j
  cases i <;> cases j <;>
    simp only [fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
      add_apply,neg_apply,zero_apply] <;> ring

theorem pairPencil_det (C D Z : CBlock I) :
    (pairPencil C D Z).det = (pairPencil C 1 0).det * (D + Z * (1-D)).det := by
  have h := congrArg Matrix.det (pairPencil_shears C D Z)
  simp only [det_mul,det_fromBlocks_zero₁₂,det_fromBlocks_zero₂₁,
    det_one,one_mul,mul_one] at h
  rw [h,pairPencil_zero,mul_one,jointForm,det_fromBlocks_zero₂₁]
  ring

theorem gaugedPair_square (r : ActualU1FiniteRegulator)
    {D Z : Op r.geometry.n} (hd : pairShape D) (hz : pairShape Z) :
    (gaugedPair D Z)^2 = (D + Z * (1-D)).det := by
  have h := pairShape_one r.geometry.n
  unfold gaugedPair
  rw [pairTrace_sq _ (slotCount_pos _) (hd.skew hz),pairPencil_det,
    ← pairTrace_sq (slotOrder _) (slotCount_pos _) (h.skew (pairShape_zero _))]
  change (gaugedPair (1 : Op r.geometry.n) 0)^2 * _ = _
  rw [gaugedPair_unit r,one_pow,one_mul]

end XuGap

#print axioms XuGap.pairPencil_shears
#print axioms XuGap.pairPencil_det
#print axioms XuGap.gaugedPair_square
