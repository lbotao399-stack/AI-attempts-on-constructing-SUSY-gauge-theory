import XuGap.TwoLineGram

/-!
# Elimination of a two by two pair of scalar diagonal blocks

The same elimination proves the determinant formula and provides
a nonnegative scalar via a diagonal entry of a Gram matrix.
-/

noncomputable section
open Matrix
namespace XuGap

abbrev SpinTwoBlock := CBlock (Fin 2)

def twoScalar (a : ℝ) : SpinTwoBlock := (a:ℂ) • (1 : SpinTwoBlock)

def modeElimination (a : ℝ) (C : SpinTwoBlock) : CBlock FourModes :=
  fromBlocks 1 0 (-C) (twoScalar a)

theorem twoScalar_det (a : ℝ) : (twoScalar a).det = (a : ℂ)^2 := by
  simp [twoScalar,det_smul]

theorem modeElimination_mul {a d u : ℝ} {B C : SpinTwoBlock} (h : C * B = twoScalar u) :
    modeElimination a C * fromBlocks (twoScalar a) B C (twoScalar d) =
    fromBlocks (twoScalar a) B 0 (twoScalar (a*d-u)) := by
  rw [modeElimination, fromBlocks_multiply, one_mul, zero_mul, add_zero,
    one_mul, zero_mul, add_zero, neg_mul, neg_mul, h]
  simp only [twoScalar, Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul, neg_add_cancel,
    smul_smul, Complex.ofReal_sub, Complex.ofReal_mul, sub_smul, sub_eq_neg_add]
  rw [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul,
    add_smul, neg_smul, mul_comm (a:ℂ)]

theorem scalarBlocks_det {a d u : ℝ} {B C : SpinTwoBlock}
    (h : C * B = twoScalar u) (ha : a ≠ 0) :
    (fromBlocks (twoScalar a) B C (twoScalar d)).det = ((a*d-u : ℝ) : ℂ)^2 := by
  have he := congrArg det (modeElimination_mul (a := a) (d := d) h)
  rw [det_mul, modeElimination, det_fromBlocks_zero₁₂, det_one, one_mul,
    det_fromBlocks_zero₂₁, twoScalar_det, twoScalar_det] at he
  exact mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha)) he

theorem eliminated_diag {a d u : ℝ} {B C : SpinTwoBlock} (h : C * B = twoScalar u) :
    (modeElimination a C * fromBlocks (twoScalar a) B C (twoScalar d) *
      (modeElimination a C)ᴴ) (Sum.inr 0) (Sum.inr 0) = ((a*d-u)*a : ℝ) := by
  rw [modeElimination_mul h, modeElimination, fromBlocks_conjTranspose,
    fromBlocks_multiply, fromBlocks_apply₂₂,zero_mul,zero_add]
  simp [twoScalar,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  ring

theorem row_square_nonneg {I J : Type} [Fintype J] (A : Matrix I J ℂ) (i : I) :
    0 ≤ ((A*Aᴴ) i i).re := by
  rw [Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_nonneg
  intro j _
  rw [conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
  exact Complex.normSq_nonneg _

theorem scalarBlocks_nonneg {a d u : ℝ} {B C : SpinTwoBlock}
    {J : Type} [Fintype J] (X : Matrix FourModes J ℂ)
    (hx : X*Xᴴ = fromBlocks (twoScalar a) B C (twoScalar d))
    (h : C * B = twoScalar u) (ha : 0 < a) : 0 ≤ a*d-u := by
  have he := row_square_nonneg (modeElimination a C * X) (Sum.inr 0)
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (modeElimination a C),
    hx,eliminated_diag h, Complex.ofReal_re] at he
  exact nonneg_of_mul_nonneg_left he ha

end XuGap

#print axioms XuGap.twoScalar_det
#print axioms XuGap.modeElimination_mul
#print axioms XuGap.scalarBlocks_det
#print axioms XuGap.eliminated_diag
#print axioms XuGap.row_square_nonneg
#print axioms XuGap.scalarBlocks_nonneg
