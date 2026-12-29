import ResidualLaw.SeaSquare

/-! Retain the full spectrum of the zero-mass half-overlap.
The same eigenvectors diagonalize the positive-mass squares, including
all zero and unit modes. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexOrder
namespace XuGap
open ActualFiniteSU2OverlapU01
set_option maxHeartbeats 2400000
set_option maxRecDepth 4400

variable {I : Type} [Fintype I] [DecidableEq I] {X : Matrix I I ℂ}

theorem gram_upper (p : X.PosSemidef) (q : (1-X).PosSemidef) (i : I) :
    p.1.eigenvalues i ≤ 1 := by
  let B := (p.1.eigenvectorUnitary : Matrix I I ℂ)
  have h : (star B * (1-X) * B).PosSemidef := q.conjTranspose_mul_mul_same B
  rw [mul_sub,mul_one,sub_mul,unitary.coe_star_mul_self,
    p.1.star_mul_self_mul_eq_diagonal] at h
  have t := h.2 (Pi.single i 1)
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.diagonal_mulVec_single,
    dotProduct_sub] at t
  have ht : (0:ℂ) ≤ 1 - (p.1.eigenvalues i : ℂ) := by simpa using t
  exact_mod_cast sub_nonneg.mp ht

theorem gram_mass_det (p : X.PosSemidef) (m : ℝ) :
    (X + (m:ℂ)^2 • (1-X)).det =
      ∏ i, ((p.1.eigenvalues i + m^2 * (1-p.1.eigenvalues i) : ℝ) : ℂ) := by
  let B := (p.1.eigenvectorUnitary : Matrix I I ℂ)
  let A := X + (m:ℂ)^2 • (1-X)
  have hid : (star B * A * B).det = A.det := by
    rw [Matrix.det_mul,Matrix.det_mul,mul_comm _ A.det,mul_assoc,
      ← Matrix.det_mul,unitary.coe_star_mul_self,Matrix.det_one,mul_one]
  change A.det = _
  rw [← hid]
  have hh : star B * A * B = Matrix.diagonal (fun i =>
      ((p.1.eigenvalues i + m^2 * (1-p.1.eigenvalues i) : ℝ) : ℂ)) := by
    dsimp only [A]
    rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_sub,mul_one,sub_mul,
      unitary.coe_star_mul_self,p.1.star_mul_self_mul_eq_diagonal]
    ext i j
    by_cases e : i = j
    · subst j
      simp
    · simp [Matrix.diagonal_apply,Matrix.one_apply,e]
  rw [hh,Matrix.det_diagonal]

variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)

theorem sea_product (h : gaugeDensity β U ≠ 0) :
    ∃ a : Slot n → ℝ, (∀ i, a i ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ m : ℝ, ‖(massive U m).det‖^2 = ∏ i, (a i + m^2 * (1-a i)) := by
  have p : (star (overlap U) * overlap U).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self _
  have q : (1-star (overlap U) * overlap U).PosSemidef := by
    rw [← sea_complement β U h]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  refine ⟨p.1.eigenvalues,fun i => ⟨p.eigenvalues_nonneg i,gram_upper p q i⟩,fun m => ?_⟩
  have eq := congrArg Matrix.det (sea_normal β U h m)
  rw [Matrix.det_mul,Matrix.star_eq_conjTranspose,Matrix.det_conjTranspose,gram_mass_det p] at eq
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod,← eq,Complex.sq_norm]
  exact Complex.normSq_eq_conj_mul_self

#print axioms XuGap.gram_upper
#print axioms XuGap.gram_mass_det
#print axioms XuGap.sea_product
end XuGap
