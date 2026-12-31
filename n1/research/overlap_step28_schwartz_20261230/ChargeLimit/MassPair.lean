import ChargeLimit.MassCompression

/-! Two directions of zero singular value in the compression are
replaced by a unitary pair. Compute the Gram matrix in place. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor

lemma compressed_entry (p : n) (A : Matrix n n ℂ) (i j : n) :
    compress p A i j = (if i=p then 0 else 1) * A i j * (if j=p then 0 else 1) := by
  rw [compress,show (Paper.drop p)ᵀ = Paper.drop p from diagonal_transpose _,
    Paper.drop,Matrix.mul_diagonal,Matrix.diagonal_mul]

lemma pair_square {p q : n} (hne : p ≠ q) (A : Matrix n n ℂ) (i j : n) :
    (star (replacePair p q A) * replacePair p q A) i j =
      (star (compress p (compress q A)) * compress p (compress q A)) i j +
        (if i=q then if j=q then 1 else 0 else 0) +
        (if i=p then if j=p then 1 else 0 else 0) := by
  have hp (a : ℂ) : a = ∑ k, if k=p then a else 0 := by simp
  have hq (a : ℂ) : a = ∑ k, if k=q then a else 0 := by simp
  rw [Matrix.mul_apply,Matrix.mul_apply,hp (if i=q then _ else 0),hq (if i=p then _ else 0),
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.star_apply,replacePair,Matrix.add_apply,twin,spike,Matrix.of_apply]
  by_cases hk : k=p
  · subst k
    simp only [compressed_entry,if_neg hne]
    split_ifs <;> simp
  by_cases h : k=q
  · subst k
    simp only [compressed_entry,if_neg hne.symm]
    split_ifs <;> simp
  simp [h,hk]

def scale (p : n) (m : ℝ) : Matrix n n ℂ :=
  diagonal fun i => if i=p then (m:ℂ)^2 else 1

lemma scale_det (p : n) (m : ℝ) : (scale p m).det = (m:ℂ)^2 := by
  simp [scale,Matrix.det_diagonal]

end ChargeLimit.MassBound
