import XuGap.WardGramPfaffian
import Mathlib.Data.Matrix.Block

/-!
# A pole-free bordered determinant

Both off-diagonal blocks have the same sign. With this convention
the determinant is exactly the square in the source order.
-/

noncomputable section
open scoped Matrix
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.WardGram

variable {N k : ℕ} (A : Kernel N) (f : Rows N k)

def border : Matrix (Fin N ⊕ Fin k) (Fin N ⊕ Fin k) ℂ :=
  Matrix.fromBlocks A (Matrix.of f)ᵀ (Matrix.of f) 0

theorem border_det (s : Skew A) :
    (border A (changeRows A f)).det = A.det * (gram A f).det := by
  let F := Matrix.of f
  let L := Matrix.fromBlocks (1 : Kernel N) (0 : Matrix (Fin N) (Fin k) ℂ)
    (-F) (1 : Kernel k)
  have hL : L.det = 1 := by
    rw [show L = Matrix.fromBlocks (1 : Kernel N) 0 (-F) (1 : Kernel k) from rfl,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, one_mul]
  have hs : Aᵀ = -A := by ext i j; exact s i j
  have he : L * border A (changeRows A f) =
      Matrix.fromBlocks A (F * A)ᵀ 0 (gram A f) := by
    unfold L border gram F
    rw [order_change, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul,Matrix.zero_mul,Matrix.neg_mul,Matrix.transpose_mul,
      add_zero,neg_add_cancel,hs,Matrix.mul_neg,neg_neg,Matrix.mul_assoc]
  have h := congrArg Matrix.det he
  rwa [Matrix.det_mul,hL,one_mul,Matrix.det_fromBlocks_zero₂₁] at h

variable [NeZero N]

theorem equation_border (e : Even N) (s : Skew A) :
    value A f ^ 2 = (border A (changeRows A f)).det := by
  have h := equation_square A e s k f
  unfold Formula at h
  rw [h,pfaffian_square A e s,border_det _ _ s,mul_comm]

theorem rows_border (e : Even N) (s : Skew A) (ha : IsUnit A) :
    orderedWord N k A f ^ 2 = (border A f).det := by
  choose g hg using fun i => Matrix.vecMul_surjective_iff_isUnit.mpr ha (f i)
  have h : changeRows A g = f := funext hg
  rw [← h]
  exact equation_border A g e s

#print axioms XuGap.WardGram.border
#print axioms XuGap.WardGram.border_det
#print axioms XuGap.WardGram.equation_border
#print axioms XuGap.WardGram.rows_border

end XuGap.WardGram
