import ChargeLimit.MassSpectrum

/-! Keep the very same ordered eigenvalues for the scalar determinant
and the lower bound on the Gram matrix. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.Curvature
open MassBound (factor weight)
variable {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
  {N : ℕ+} {t r : ℝ}

def modes (A : Matrix n n ℂ) :=
  (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues

lemma nonneg (A : Matrix n n ℂ) (i : n) : 0 ≤ modes A i :=
  (Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i

lemma le_one (h : ‖A‖ ≤ 1) (i : n) : modes A i ≤ 1 := by
  letI : Nonempty n := ⟨i⟩
  have hp := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  have he : ‖modes A i‖ ≤ ‖Aᴴ * A‖ :=
    spectrum.norm_le_norm_of_mem (hp.eigenvalues_mem_spectrum_real i)
  rw [Real.norm_eq_abs,abs_of_nonneg (nonneg A i),Matrix.l2_opNorm_conjTranspose_mul_self] at he
  exact he.trans (mul_le_one₀ h (norm_nonneg _) h)

theorem mass_product (A : Matrix n n ℂ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    weight t A = ∏ i, factor t (modes A i) := by
  have hp := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  let e := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hp.eigenvectorUnitary
  let f : n → ℂ := fun i => modes A i
  have he : star A * A = e (diagonal f) := hp.spectral_theorem
  have eq : MassBound.gram t A = e (diagonal (fun i => (factor t (modes A i) : ℂ))) := by
    rw [MassBound.diag_shift,map_add,LinearMapClass.map_smul_of_tower,
      LinearMapClass.map_smul_of_tower,map_one,← he,MassBound.gram]
  rw [MassBound.weight,eq,Matrix.det_map,Matrix.det_diagonal,← Complex.ofReal_prod,
    Complex.norm_of_nonneg (Finset.prod_nonneg fun i _ =>
      MassBound.factor_nonneg ht (nonneg A i))]

theorem gram_le (h : ∀ i, r ≤ modes A i) :
    (star A * A - r • (1 : Matrix n n ℂ)).PosSemidef := by
  have hp := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  let e := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hp.eigenvectorUnitary
  let f : n → ℂ := fun i => modes A i
  have he : star A * A = e (diagonal f) := hp.spectral_theorem
  have hr : (diagonal f - r • (1 : Matrix n n ℂ)).PosSemidef := by
    rw [← diagonal_one',← diagonal_smul,diagonal_sub]
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    simp only [Pi.smul_apply,Pi.one_apply,Complex.real_smul,mul_one,f]
    exact sub_nonneg.mpr (by exact_mod_cast h i)
  have eh : star A * A - r • (1 : Matrix n n ℂ) = e (diagonal f - r • 1) := by
    rw [map_sub,LinearMapClass.map_smul_of_tower,map_one,he]
  rw [eh]
  exact hr.mul_mul_conjTranspose_same _

end ChargeLimit.Curvature
