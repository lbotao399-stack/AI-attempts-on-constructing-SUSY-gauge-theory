import ChargeLimit.MassGram

/-! A common singular spectrum for all comparison masses. No
logarithms of determinants are needed at zero eigenvalues. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Pressure

def factor (m x : ℝ) := m^2 + (1-m^2) * x

lemma factor_nonneg {m x : ℝ} (hm : m ∈ Set.Icc (0:ℝ) 1) (hx : 0 ≤ x) :
    0 ≤ factor m x := add_nonneg (sq_nonneg m) (mul_nonneg (complement hm.1 hm.2) hx)

omit [Fintype n] in
lemma diag_shift (f : n → ℝ) (m : ℝ) :
    diagonal (fun i => (factor m (f i) : ℂ)) =
      m^2 • (1 : Matrix n n ℂ) + (1-m^2) • diagonal (fun i => (f i : ℂ)) := by
  ext i j : 1
  by_cases h : i=j
  · simp [h,factor,Complex.real_smul]
  simp [h]

theorem spectrum (A : Matrix n n ℂ) :
    ∃ f : n → ℝ, (∀ i, 0 ≤ f i) ∧ (∑ i, f i) = size A ∧
      ∀ m ∈ Set.Icc (0:ℝ) 1, weight m A = ∏ i, factor m (f i) := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self A
  let f := hp.isHermitian.eigenvalues
  refine ⟨f,hp.eigenvalues_nonneg,?_,?_⟩
  · rw [Pressure.size_trace,show star A = Aᴴ from rfl,hp.isHermitian.trace_eq_sum_eigenvalues]
    simp [f]
  intro m hm
  let e := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hp.isHermitian.eigenvectorUnitary
  have he : star A * A = e (diagonal (fun i => (f i : ℂ))) :=
    hp.isHermitian.spectral_theorem
  have eq : gram m A = e (diagonal (fun i => (factor m (f i) : ℂ))) := by
    rw [diag_shift,map_add,LinearMapClass.map_smul_of_tower,LinearMapClass.map_smul_of_tower,map_one,← he,gram]
  rw [weight,eq,Matrix.det_map,Matrix.det_diagonal,← Complex.ofReal_prod,
    Complex.norm_of_nonneg (Finset.prod_nonneg fun i _ => factor_nonneg hm
      (hp.eigenvalues_nonneg i))]

end ChargeLimit.MassBound
