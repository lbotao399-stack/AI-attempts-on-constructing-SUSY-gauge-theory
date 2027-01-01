import ChargeLimit.CurvatureSpectrum

/-! A spectral lower bound gives a contractive scaled right inverse.
No positivity assumption on the skew matrix itself occurs. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.Curvature
open MassBound (factor weight)
variable {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
  {N : ℕ+} {t r : ℝ}

theorem contract (h : (1 - star A * A).PosSemidef) : ‖A‖ ≤ 1 := by
  apply Minor.energy_iff.mpr
  intro v
  have he := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 v
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,sub_nonneg,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec,show star A = Aᴴ from rfl,← Matrix.star_mulVec,
    MassBound.squared,MassBound.squared] at he
  exact_mod_cast he

theorem right_inverse (hu : IsUnit A.det) (h : ∀ i, r^2 ≤ modes A i) :
    ∃ B, ‖B‖ ≤ 1 ∧ A * B = (r:ℂ) • (1 : Matrix n n ℂ) := by
  refine ⟨r • A⁻¹,contract ?_,?_⟩
  · have he := (gram_le h).conjTranspose_mul_mul_same A⁻¹
    have h1 : A⁻¹ᴴ * star A = 1 := by
      rw [show star A = Aᴴ from rfl,← Matrix.conjTranspose_mul,
        Matrix.mul_nonsing_inv _ hu,Matrix.conjTranspose_one]
    rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,h1,Matrix.one_mul,
      Matrix.mul_nonsing_inv _ hu,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at he
    rw [star_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq]
    exact he
  rw [Matrix.mul_smul,Matrix.mul_nonsing_inv _ hu,Complex.coe_smul]

end ChargeLimit.Curvature
