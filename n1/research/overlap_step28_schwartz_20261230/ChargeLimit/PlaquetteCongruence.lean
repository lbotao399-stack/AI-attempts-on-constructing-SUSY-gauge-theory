import ChargeLimit.PlaquetteChiral

/-! Congruence, with transpose and without complex conjugation. For
square output the determinant tests the effective row rank exactly. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Plaquette
open Haar Contact ChargeLimit.Finite
variable {N : ℕ+} {c : SU2 → ℝ}


def rows {ι : Type} (Z : MatrixZ) (s : Bool) (out : ι → Paper.Field) : Matrix ι Mode ℂ :=
  Matrix.of fun i => coeffs Z (out i) s

def transported {ι : Type} (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (s : Bool)
    (T : Matrix ι Mode ℂ) : Matrix ι ι ℂ :=
  T * chiralize s (block N β c) * Tᵀ

lemma transported_apply {ι : Type} (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (s : Bool)
    (T : Matrix ι Mode ℂ) (i j : ι) :
    transported N β c s T i j =
      ∑ t : Mode × Mode, T i t.1 * T j t.2 * chiralize s (block N β c) t.1 t.2 := by
  rw [transported,Matrix.mul_apply]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply,Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem transported_det (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (s : Bool) (T : Matrix Mode Mode ℂ) :
    (transported N β c s T).det = (T.det * ((block N β c).det : ℂ))^2 := by
  rw [transported,Matrix.det_mul,Matrix.det_mul,chiralize_det,Matrix.det_transpose]
  ring

theorem transported_unit (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (s : Bool) (T : Matrix Mode Mode ℂ) :
    IsUnit (transported N β c s T) ↔ IsUnit T := by
  have he := Complex.ofReal_ne_zero.mpr (block_positive N β hc).det_pos.ne'
  rw [Matrix.isUnit_iff_isUnit_det,transported_det,Matrix.isUnit_iff_isUnit_det T]
  simp [isUnit_iff_ne_zero,he]

theorem transported_alt {ι : Type} (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (s : Bool)
    (T : Matrix ι Mode ℂ) : (transported N β c s T)ᵀ = -transported N β c s T := by
  have ha : (chiralize s (block N β c))ᵀ = -chiralize s (block N β c) := by
    ext i j : 1
    rw [transpose_apply,neg_apply,chiralize_apply,chiralize_apply,
      show block N β c j.1 i.1 = block N β c i.1 j.1 from gram_symm β c _ _,
      omega_alt s j.2 i.2,mul_neg]
  rw [transported,Matrix.transpose_mul,Matrix.transpose_mul,transpose_transpose,
    ha,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]

end ChargeLimit.Plaquette
