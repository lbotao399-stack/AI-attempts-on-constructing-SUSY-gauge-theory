import ChargeLimit.MinorEnergy

/-! Frobenius square, using the same Euclidean coordinates as the
operator norm. The dimension will be kept explicit throughout. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Pressure
variable {n : Type} [Fintype n] {N : ℕ+}

def size (A : Matrix n n ℂ) : ℝ := ∑ j, Minor.energy (A.col j)

lemma size_nonneg (A : Matrix n n ℂ) : 0 ≤ size A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma expand (A : Matrix n n ℂ) : size A = ∑ j, ∑ i, ‖A i j‖^2 := rfl

lemma adjoint (A : Matrix n n ℂ) : size (star A) = size A := by
  change size Aᴴ = _
  simp only [expand,Matrix.conjTranspose_apply,norm_star]
  rw [Finset.sum_comm]

lemma negative (A : Matrix n n ℂ) : size (-A) = size A := by
  simp only [expand,Matrix.neg_apply,norm_neg]

lemma real_smul (r : ℝ) (A : Matrix n n ℂ) : size (r • A) = r^2 * size A := by
  simp only [expand,Matrix.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    Finset.mul_sum]

lemma size_trace (A : Matrix n n ℂ) : size A = (Matrix.trace (star A * A)).re := by
  rw [expand,Matrix.trace,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = ((Aᴴ * A) j j).re
  rw [Matrix.mul_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_apply,Complex.star_def,mul_comm,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

lemma size_one (n : Type) [Fintype n] [DecidableEq n] :
    size (1 : Matrix n n ℂ) = Fintype.card n := by
  rw [size_trace,star_one,mul_one,Matrix.trace_one,Complex.natCast_re]

variable [DecidableEq n]

lemma size_unit {A : Matrix n n ℂ} (h : star A * A = 1) : size A = Fintype.card n := by
  rw [size_trace,h,Matrix.trace_one,Complex.natCast_re]

lemma left_unit {U : Matrix n n ℂ} (h : star U * U = 1) (A : Matrix n n ℂ) :
    size (U*A) = size A := by
  rw [size_trace,size_trace,star_mul,Matrix.mul_assoc,← Matrix.mul_assoc (star U),h,one_mul]

lemma right_unit {U : Matrix n n ℂ} (h : U * star U = 1) (A : Matrix n n ℂ) :
    size (A*U) = size A := by
  rw [← adjoint,star_mul,left_unit (by rwa [star_star]),adjoint]

end ChargeLimit.Pressure
