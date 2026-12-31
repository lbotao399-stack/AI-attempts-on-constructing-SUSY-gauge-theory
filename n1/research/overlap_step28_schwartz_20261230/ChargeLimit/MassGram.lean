import ChargeLimit.MassMonotone

/-! Interpolate the squared singular values with one. The fourth
root of this determinant will be an exact massive vacuum weight. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}

def gram (m : ℝ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  m^2 • (1 : Matrix n n ℂ) + (1-m^2) • (star A * A)

def weight (m : ℝ) (A : Matrix n n ℂ) := ‖(gram m A).det‖

variable {m : ℝ} {A B : Matrix n n ℂ}

lemma complement (hp : 0 ≤ m) (hl : m ≤ 1) : 0 ≤ 1-m^2 := by nlinarith

lemma gram_positive (hp : 0 ≤ m) (hl : m ≤ 1) (A : Matrix n n ℂ) :
    (gram m A).PosSemidef :=
  (Matrix.PosSemidef.one.smul (sq_nonneg m)).add
    ((Matrix.posSemidef_conjTranspose_mul_self A).smul (complement hp hl))

omit [DecidableEq n] in
lemma squared (v : n → ℂ) : star v ⬝ᵥ v = (Minor.energy v : ℂ) := by
  simp only [dotProduct,Pi.star_apply,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq,Minor.energy,Complex.ofReal_sum]

lemma contraction (h : ‖A‖ ≤ 1) : (1 - star A * A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one.sub (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian,
    fun v => ?_⟩
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,sub_nonneg,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec,show star A = Aᴴ from rfl,← Matrix.star_mulVec,squared,squared]
  exact_mod_cast Minor.energy_iff.mp h v

theorem determinant_le (m : ℝ) (h : ‖A‖ ≤ 1) : ‖A.det‖^2 ≤ weight m A := by
  have he : gram m A - star A * A = m^2 • (1 - star A * A) := by
    rw [gram,sub_smul,one_smul,smul_sub]
    abel
  have hb := norm_mono (B:=gram m A) (Matrix.posSemidef_conjTranspose_mul_self A)
    (by rw [show Aᴴ = star A from rfl,he]; exact (contraction h).smul (sq_nonneg _))
  rwa [Matrix.det_mul,Matrix.det_conjTranspose,norm_mul,norm_star,← sq] at hb

lemma weight_mono (hp : 0 ≤ m) (hl : m ≤ 1) (h : (star B * B - star A * A).PosSemidef) :
    weight m A ≤ weight m B := by
  apply norm_mono (gram_positive hp hl A)
  rw [gram,gram,add_sub_add_left_eq_sub,← smul_sub]
  exact h.smul (complement hp hl)

lemma gram_factor (hm : 0 < m) (A : Matrix n n ℂ) :
    gram m A = m^2 • ((1 : Matrix n n ℂ) +
      ((1-m^2)/m^2) • (star A * A)) := by
  rw [gram,smul_add,smul_smul,mul_div_cancel₀ _ (pow_ne_zero _ hm.ne')]

lemma star_eq (hm : 0 < m) (A : Matrix n n ℂ) : weight m (star A) = weight m A := by
  rw [weight,weight,gram_factor hm,gram_factor hm,star_star,Matrix.det_smul_of_tower,
    Matrix.det_smul_of_tower,← Algebra.smul_mul_assoc,Matrix.det_one_add_mul_comm,
    Algebra.mul_smul_comm]

end ChargeLimit.MassBound
