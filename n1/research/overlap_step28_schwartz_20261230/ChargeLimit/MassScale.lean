import ChargeLimit.MassPair

/-! In the compressed directions the two diagonal entries change
from one to m². The determinant cost is exactly m⁴. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor

lemma rescale {p q : n} (hne : p ≠ q) (m : ℝ) (A : Matrix n n ℂ) :
    scale p m * (scale q m * gram m (replacePair p q A)) =
      gram m (compress p (compress q A)) := by
  ext i j : 1
  rw [scale,scale,Matrix.diagonal_mul,Matrix.diagonal_mul,gram,gram,
    Matrix.add_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.smul_apply,
    pair_square hne,Matrix.one_apply]
  have hz (h : i=p ∨ i=q) :
      (star (compress p (compress q A)) * compress p (compress q A)) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rcases h with rfl|rfl <;> simp [Matrix.star_apply,compressed_entry]
  by_cases h : i=p
  · rw [hz (.inl h)]
    subst i
    by_cases he : p=j
    · subst j
      simp [hne,Complex.real_smul]
    simp [hne,he,Ne.symm he]
  by_cases h' : i=q
  · rw [hz (.inr h')]
    subst i
    by_cases he : q=j
    · subst j
      simp [h,Complex.real_smul]
    simp [h,he,Ne.symm he]
  simp [h,h']

lemma scale_weight {p q : n} (hne : p ≠ q) (m : ℝ) (A : Matrix n n ℂ) :
    m^4 * weight m (replacePair p q A) = weight m (compress p (compress q A)) := by
  rw [weight,weight,← rescale hne,Matrix.det_mul,Matrix.det_mul,scale_det,scale_det,
    norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

theorem replace_le {p q : n} (hne : p ≠ q) {m : ℝ} (hp : 0 < m) (hl : m ≤ 1)
    (A : Matrix n n ℂ) :
    m^4 * weight m (replacePair p q A) ≤ weight m A := by
  rw [scale_weight hne]
  exact (compress_le hp hl p _).trans (compress_le hp hl q A)

end ChargeLimit.MassBound
