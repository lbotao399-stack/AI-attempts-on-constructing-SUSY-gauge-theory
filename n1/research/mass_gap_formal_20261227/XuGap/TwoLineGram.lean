import XuGap.ModeProjection
import XuGap.ZeroModeBlocks

/-!
# The two selected lines form a square restriction on the four modes
-/

noncomputable section
open Matrix Module
namespace XuGap

variable {n : ℕ} [NeZero n] {D K : CBlock (FullSlot n)}

def modeSlots (p q : MajoranaPairs n) : FourModes → FullSlot n :=
  Sum.elim (lineIndex p) (lineIndex q)

theorem one_line_gram (E : Matrix (FullSlot n) FourModes ℂ) (p : MajoranaPairs n)
    (a b : FourModes) :
    (Eᴴ * pairDiag (pairBit p) * E) a b =
      ∑ j, star (E (lineIndex p j) a) * E (lineIndex p j) b := by
  rw [Matrix.mul_apply, ← (pairOrder n).sum_comp, Fintype.sum_prod_type]
  simp only [pairDiag,mul_diagonal,conjTranspose_apply,pairLabel_order,pairBit]
  rw [Finset.sum_eq_single p]
  · simp [lineIndex]
  · intro q _ hq
    simp [hq]
  · simp

theorem two_line_gram (E : Matrix (FullSlot n) FourModes ℂ) (p q : MajoranaPairs n) :
    Eᴴ * pairDiag (pairBit p + pairBit q) * E =
      (E.submatrix (modeSlots p q) id)ᴴ * E.submatrix (modeSlots p q) id := by
  rw [pairDiag_add, Matrix.mul_add, Matrix.add_mul]
  ext i j
  rw [Matrix.add_apply, one_line_gram, one_line_gram, Matrix.mul_apply, Fintype.sum_sum_type]
  rfl

theorem plusKernel.two_gram (k : plusKernel D K) (h : chargedOverlap D) (hn : Even n)
    (hd : finrank ℂ (LinearMap.ker D.mulVecLin) = 4)
    {p q : MajoranaPairs n} (hp : validPlusPair p q) :
    centeredPairPf D p q ^ 2 =
      (K.submatrix (modeSlots p q) (modeSlots p q)).det * (D+K).det := by
  obtain ⟨E,e⟩ := modeFrame_exists hd
  have h₂ : 2 < finrank ℂ (LinearMap.ker D.mulVecLin) := by omega
  rw [h.centered_eq_raw hn h₂, h.raw_square hn hp.1,
    k.gram_det h e ((pairBit_plus hp.2.1).add (pairBit_plus hp.2.2)), two_line_gram]
  congr 1
  rw [det_mul, mul_comm, ← det_mul]
  congr 1
  rw [k.frame_eq e]
  rfl

end XuGap

#print axioms XuGap.one_line_gram
#print axioms XuGap.two_line_gram
#print axioms XuGap.plusKernel.two_gram
