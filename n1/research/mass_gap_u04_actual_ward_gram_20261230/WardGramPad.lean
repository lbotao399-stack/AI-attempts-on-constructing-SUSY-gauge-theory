import XuGap.WardGramMixed

/-!
# A determinant estimate with a contractive background

The two borders are scaled independently. This is useful when the
change of reference acts on only one side of the matrix.
-/

noncomputable section
open scoped Matrix BigOperators
namespace XuGap.WardGram

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable (A : Matrix J J ℂ) (X Y : Matrix I J ℂ)

def pad := Matrix.fromBlocks A Yᵀ X 0

def extend (J : Type*) [DecidableEq J] (G : Matrix I I ℂ) :=
  Matrix.fromBlocks (1 : Matrix J J ℂ) 0 0 G

theorem extend_det (G : Matrix I I ℂ) : (extend J G).det = G.det := by
  rw [extend,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul]

theorem pad_scales : pad A X Y =
    extend J (weights X) * pad A (normalRows X) (normalRows Y) * extend J (weights Y)ᵀ := by
  unfold extend pad
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, restore_rows, ← Matrix.transpose_mul]

theorem pad_normal (ha : ∀ T, energy (A * T) ≤ energy T)
    (hx : energy X ≤ Fintype.card I) (hy : energy Y ≤ Fintype.card I) :
    ‖(pad A X Y).det‖ ≤ 1 := by
  unfold pad
  by_cases h : (Matrix.fromBlocks A Yᵀ X 0).det = 0
  · simp [h]
  have he := right_of_block A Yᵀ X h
  rw [remove_rows]
  apply det_unit
  rw [energy_block,energy_transpose,Fintype.card_sum,Nat.cast_add]
  have hr := ha (rest X)
  rw [rest_energy X he] at hr
  linarith

theorem pad_bound (ha : ∀ T, energy (A * T) ≤ energy T) :
    ‖(pad A X Y).det‖ ≤ (∏ i, len (X i)) * ∏ i, len (Y i) := by
  rw [pad_scales,Matrix.det_mul,Matrix.det_mul,extend_det,extend_det,Matrix.det_transpose,
    norm_mul,norm_mul,weights_det,weights_det]
  have h := pad_normal A _ _ ha (energy_normalRows X) (energy_normalRows Y)
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => len_nonneg _)
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => len_nonneg _) h

#print axioms XuGap.WardGram.pad
#print axioms XuGap.WardGram.extend
#print axioms XuGap.WardGram.extend_det
#print axioms XuGap.WardGram.pad_scales
#print axioms XuGap.WardGram.pad_normal
#print axioms XuGap.WardGram.pad_bound

end XuGap.WardGram
