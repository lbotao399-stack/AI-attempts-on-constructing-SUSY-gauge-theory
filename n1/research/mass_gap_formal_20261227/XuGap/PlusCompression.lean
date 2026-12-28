import XuGap.PlusShear

/-!
# Exact mass-pencil determinant on a pure plus kernel

The marks need not commute with the kernel projection. Eliminating the
off-diagonal inverse leaves a determinant on the original kernel.
-/

noncomputable section
open Matrix
namespace XuGap

variable {n : ℕ} [NeZero n] {D K : CBlock (FullSlot n)} {m : MajoranaPairs n → ℝ}

theorem plusWeight.left (hm : plusWeight m) : spinGrade n * pairDiag m = pairDiag m := by
  rw [← pairDiag_grade, hm]

theorem plusKernel.shear (k : plusKernel D K) (h : chargedOverlap D)
    (hm : plusWeight m) :
    let X := pairDiag m * ((D+K)⁻¹ - 1)
    X * spinGrade n = -X ∧ spinGrade n * X = X := by
  constructor
  · dsimp only
    have he : ((D+K)⁻¹-1) * spinGrade n = -(spinGrade n * ((D+K)⁻¹-1)) :=
      by rw [(k.fill_gw h).inv_odd (k.regular h), neg_neg]
    rw [mul_assoc,he,mul_neg,← mul_assoc,hm]
  · dsimp only
    rw [← mul_assoc,hm.left]

theorem plusKernel.pencil_factor (k : plusKernel D K) (h : chargedOverlap D)
    (hm : plusWeight m) :
    let X := pairDiag m * ((D+K)⁻¹ - 1)
    pairPencil D m = (1+X) * (1+(pairDiag m-1)*K) * (D+K) := by
  let X := pairDiag m * ((D+K)⁻¹ - 1)
  have ht : X * spinGrade n = -X := (k.shear h hm).1
  have hk := odd_kills_plus ht k.plus
  have hb := odd_kills_plus ht hm.left
  have hz : X * ((pairDiag m - 1) * K) = 0 := by
    rw [← mul_assoc, mul_sub, hb, mul_one, zero_sub, neg_mul, hk,neg_zero]
  change pairPencil D m = (1+X) * (1+(pairDiag m-1)*K) * (D+K)
  have he : pairPencil D m * (D+K)⁻¹ = (1+X) * (1+(pairDiag m-1)*K) := by
    rw [add_mul 1 X, one_mul, mul_add X, mul_one, hz, add_zero, pairPencil,
      add_mul, mul_assoc, sub_mul, one_mul, k.complement h, sub_mul, one_mul, mul_sub, mul_sub,
      mul_one]
    unfold X
    rw [mul_sub, mul_one]
    abel
  rw [← he, mul_assoc, (k.inverse h).2, mul_one]

theorem plusKernel.pencil_det (k : plusKernel D K) (h : chargedOverlap D)
    (hm : plusWeight m) :
    (pairPencil D m).det = (1+(pairDiag m-1)*K).det * (D+K).det := by
  obtain ⟨ht,hl⟩ := k.shear h hm
  rw [k.pencil_factor h hm, det_mul, det_mul, plus_shear_det ht hl, one_mul]

end XuGap

#print axioms XuGap.plusWeight.left
#print axioms XuGap.plusKernel.shear
#print axioms XuGap.plusKernel.pencil_factor
#print axioms XuGap.plusKernel.pencil_det
