import XuGap.LineBessel
import XuGap.ModeElimination
import XuGap.MagneticRows

/-!
# The scalar mixed minor from the original zero projection

The vanishing first-line case uses Bessel and no division.
-/

noncomputable section
open Matrix
namespace XuGap

variable {n : ℕ} [NeZero n] {D K : CBlock (FullSlot n)}

def lineMinor (K : CBlock (FullSlot n)) := pairMinor (lineMass K) (lineOverlap K)

theorem plusKernel.sub_blocks (k : plusKernel D K) (h : chargedOverlap D)
    (p q : MajoranaPairs n) :
    K.submatrix (modeSlots p q) (modeSlots p q) =
    fromBlocks (twoScalar (lineMass K p)) (lineBlock K p q) (lineBlock K q p)
      (twoScalar (lineMass K q)) := by
  unfold twoScalar
  rw [← k.diagonal h, ← k.diagonal h]
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> rfl

theorem plusKernel.off_product (k : plusKernel D K) (h : chargedOverlap D)
    (p q : MajoranaPairs n) :
    lineBlock K q p * lineBlock K p q = twoScalar (lineOverlap K p q) := by
  rw [k.block_norm h, k.overlap_comm h p q]
  rfl

theorem plusKernel.zero_minor (k : plusKernel D K) {p : MajoranaPairs n}
    (hp : lineMass K p = 0) (q : MajoranaPairs n) : lineMinor K p q = 0 := by
  have hz : lineOverlap K p q = 0 :=
    le_antisymm ((k.overlap_le p q).trans_eq hp) (lineOverlap_nonneg _ _ _)
  simp [lineMinor,pairMinor,hp,hz]

theorem plusKernel.minor_det (k : plusKernel D K) (h : chargedOverlap D)
    (p q : MajoranaPairs n) :
    (K.submatrix (modeSlots p q) (modeSlots p q)).det = (lineMinor K p q : ℂ)^2 := by
  rw [k.sub_blocks h]
  by_cases ha : lineMass K p = 0
  · rw [k.block_zero h ha q, det_fromBlocks_zero₁₂, k.zero_minor ha q, twoScalar_det, ha]
    norm_num
  exact scalarBlocks_det (k.off_product h p q) ha

theorem plusKernel.minor_nonneg (k : plusKernel D K) (h : chargedOverlap D)
    (p q : MajoranaPairs n) : 0 ≤ lineMinor K p q := by
  rcases (k.mass_nonneg p).eq_or_lt with ha | ha
  · exact le_of_eq (k.zero_minor ha.symm q).symm
  let X := K.submatrix (modeSlots p q) id
  have hx : X * Xᴴ = K.submatrix (modeSlots p q) (modeSlots p q) := by
    have hk : Kᴴ = K := k.self
    unfold X
    rw [conjTranspose_submatrix,hk]
    exact (submatrix_mul_equiv K K _ (Equiv.refl _) _).trans
      (congrArg (fun A => A.submatrix (modeSlots p q) (modeSlots p q)) k.square)
  exact scalarBlocks_nonneg X (hx.trans (k.sub_blocks h p q)) (k.off_product h p q) ha

end XuGap

#print axioms XuGap.plusKernel.sub_blocks
#print axioms XuGap.plusKernel.off_product
#print axioms XuGap.plusKernel.zero_minor
#print axioms XuGap.plusKernel.minor_det
#print axioms XuGap.plusKernel.minor_nonneg
