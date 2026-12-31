import ChargeLimit.MinorVacuum
import Paper.Vary

/-! Deleting a generator leaves the product with that generator
unchanged. A deleted generator absent from the remaining word forces
a zero Berezin integral. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Minor
open Contact
variable {N : ℕ+}
variable {n : Type} [Fintype n] [DecidableEq n]

def compress (p : n) (A : Matrix n n ℂ) := (drop p)ᵀ * A * drop p

lemma compress_alt {A : Matrix n n ℂ} (ha : Aᵀ = -A) (p : n) :
    (compress p A)ᵀ = -compress p A := by
  rw [compress,Matrix.transpose_mul,Matrix.transpose_mul,transpose_transpose,ha,
    Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]

lemma det_drop (p : n) : (drop p).det = 0 := by
  rw [drop,Matrix.det_diagonal]
  exact Finset.prod_eq_zero (Finset.mem_univ p) (if_pos rfl)

lemma drop_word {p : n} {l : List n} (h : p ∉ l) : Paper.subst (drop p) (word l) = word l := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    rw [List.mem_cons,not_or] at h
    rw [show word (a::l) = gen a * word l by simp [word],map_mul,drop_gen,
      if_neg (Ne.symm h.1),ih h.2]

theorem deleted {p : n} {l : List n} (h : p ∉ l) (A : Matrix n n ℂ) :
    berezinOn (gaussianOn (compress p A) * word l) = 0 := by
  have e := berezin_subst (drop p) (gaussianOn A * word l)
  rw [map_mul,gaussian_subst,drop_word h,det_drop,zero_mul] at e
  exact e

lemma drop_right (p : n) (X : Grass n) : Paper.subst (drop p) X * gen p = X * gen p := by
  rw [drop_spec,sub_mul,mul_assoc,gen_sq,mul_zero,sub_zero]

lemma drop_both (A : Matrix n n ℂ) (p q : n) :
    gaussianOn (compress p (compress q A)) * (gen p * gen q) =
      gaussianOn A * (gen p * gen q) := by
  rw [compress,← gaussian_subst,← mul_assoc,drop_right,mul_assoc,gen_swap p q,
    mul_neg,mul_neg,← mul_assoc,compress,← gaussian_subst,drop_right,mul_assoc]

end ChargeLimit.Minor
