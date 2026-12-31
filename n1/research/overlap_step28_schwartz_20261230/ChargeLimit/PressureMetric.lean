import ChargeLimit.PressureFrob

/-! Estimates comparing the squared Frobenius norm with the operator
norm. A unitary factor close to the identity forces a small
skew-Hermitian part in the corresponding polar decomposition. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Pressure
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}

lemma mul_bound (A B : Matrix n n ℂ) : size (A*B) ≤ ‖A‖^2 * size B := by
  rw [size,size,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := l2_opNorm_mulVec A (WithLp.toLp 2 (B.col j))
  have e := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at e
  exact e

omit [DecidableEq n] in
lemma parallelogram (A B : Matrix n n ℂ) :
    size (A+B) + size (A-B) = 2 * (size A + size B) := by
  simp only [expand,Matrix.add_apply,Matrix.sub_apply,← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im]
  ring

omit [DecidableEq n] in
lemma double (A B : Matrix n n ℂ) : size (A+B) ≤ 2 * (size A + size B) :=
  (le_add_of_nonneg_right (size_nonneg (A-B))).trans_eq (parallelogram A B)

lemma polar (K V : Matrix n n ℂ) (h : star V * K = star K * V) :
    size (K - star K) ≤ 4 * ‖K‖^2 * size (1 - V) := by
  let R := star K * (1 - V)
  have he : K - star K = star R + -R := by
    unfold R
    rw [star_mul,star_sub,star_one,star_star,sub_mul,one_mul,mul_sub,mul_one,h]
    abel
  rw [he]
  have hb := mul_bound (star K) (1 - V)
  rw [norm_star] at hb
  refine (double _ _).trans ?_
  rw [adjoint,negative]
  change size R ≤ _ at hb
  linarith

theorem half_sum {V : Matrix n n ℂ} (hv : star V * V = 1) :
    size ((1/2:ℝ) • (1 + V)) = Fintype.card n - size (1 - V) / 4 := by
  rw [real_smul]
  have h := parallelogram 1 V
  rw [size_one,size_unit hv] at h
  linarith

end ChargeLimit.Pressure
