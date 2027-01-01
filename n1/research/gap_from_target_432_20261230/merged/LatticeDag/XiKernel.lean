import BalanceGenerator
import GoT.Proof.StaticField
import LatticeDag.FieldNodes
import LatticeDag.XiTransfer

/-!
# A functional with a smooth kernel obeys the local rules

`K k x V` are correlation functions at pairwise different Euclidean points, for labels of a theory `T`. `Clauses` lists what
`FieldNodes` gives for the limit of A. From it this file proves the clauses `rules`, `rotate` and `separating` of
`LatticeGap.Xi.EuclideanVacuum` for every functional `ω` with the kernel `K` (`Rep`). There is no lattice and no leaf here.
-/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap Function

namespace LatticeDag.Xi

variable {T : Theory}

section kernel


/-! ## Rotations -/

/-- `x ↦ A x Bᵀ` for unitary `A, B`. -/
theorem exists_rotation (A B : SL2) (hA : A.1 ∈ unitary M2) (hB : B.1 ∈ unitary M2) :
    ∃ R : E4 ≃ₗᵢ[ℝ] E4, ∀ x, euc (R x) = A.1 * euc x * B.1ᵀ := by
  -- the matrices of points
  have shape (S : SL2) (hS : S.1 ∈ unitary M2) : S.1 1 1 = conj (S.1 0 0) ∧ S.1 1 0 = -conj (S.1 0 1) := by
    have a : star S.1 = S.1.adjugate := by
      have h1 : star S.1 * S.1 = 1 := (Unitary.mem_iff.mp hS).1
      have h2 : S.1 * S.1.adjugate = 1 := by rw [Matrix.mul_adjugate, S.2, one_smul]
      calc star S.1 = star S.1 * (S.1 * S.1.adjugate) := by rw [h2, mul_one]
        _ = S.1.adjugate := by rw [← mul_assoc, h1, one_mul]
    have a0 := congrFun (congrFun a 0) 0
    have a1 := congrFun (congrFun a 1) 0
    simp [Matrix.star_apply, Matrix.adjugate_fin_two] at a0 a1
    exact ⟨a0.symm, by rw [a1]; ring⟩
  let co : M2 → E4 := fun M => (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![(M 0 0).re, -(M 0 1).im, -(M 0 1).re, -(M 0 0).im]
  have euc_co (M : M2) (h1 : M 1 1 = conj (M 0 0)) (h2 : M 1 0 = -conj (M 0 1)) : euc (co M) = M := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [euc, tm, pauli, co, Fin.sum_univ_four, Matrix.sum_apply, h1, h2, Complex.ext_iff]
  have e11 (x : E4) : euc x 1 1 = conj (euc x 0 0) := by
    simp [euc, tm, pauli, Fin.sum_univ_four, Matrix.sum_apply, Complex.ext_iff]
  have e10 (x : E4) : euc x 1 0 = -conj (euc x 0 1) := by
    simp [euc, tm, pauli, Fin.sum_univ_four, Matrix.sum_apply, Complex.ext_iff]
  have det (x : E4) : (euc x).det = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, Matrix.det_fin_two]
    simp [euc, tm, pauli, Fin.sum_univ_four, Matrix.sum_apply, Complex.ext_iff, pow_two]
    constructor <;> ring
  have key (x : E4) : euc (co (A.1 * euc x * B.1ᵀ)) = A.1 * euc x * B.1ᵀ := by
    obtain ⟨a1, a2⟩ := shape A hA
    obtain ⟨b1, b2⟩ := shape B hB
    refine euc_co _ ?_ ?_
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, map_add, map_mul, e11 x, e10 x, a1, a2, b1, b2,
        map_neg, conj_conj]
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, map_add, map_mul, e11 x, e10 x, a1, a2, b1, b2,
        map_neg, conj_conj]
      ring
  have eadd (x y : E4) : euc (x + y) = euc x + euc y := by
    simp only [euc, PiLp.add_apply, ofReal_add, add_smul, Finset.sum_add_distrib]
  have esmul (c : ℝ) (x : E4) : euc (c • x) = (c : ℂ) • euc x := by
    simp only [euc, PiLp.smul_apply, smul_eq_mul, ofReal_mul, mul_smul, Finset.smul_sum]
  let R : E4 →ₗ[ℝ] E4 :=
    { toFun := fun x => co (A.1 * euc x * B.1ᵀ)
      map_add' := fun x y => euc_inj (by beta_reduce; rw [eadd (co _), key, key, key, eadd, mul_add, add_mul])
      map_smul' := fun c x => euc_inj (by
        beta_reduce; rw [RingHom.id_apply, esmul c (co _), key, key, esmul, _root_.Matrix.mul_smul, _root_.Matrix.smul_mul, coe_smul]) }
  have nR (x : E4) : ‖R x‖ = ‖x‖ := by
    have : ((‖R x‖ ^ 2 : ℝ) : ℂ) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← det, ← det]
      change (euc (co (A.1 * euc x * B.1ᵀ))).det = _
      rw [key, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, A.2, B.2, one_mul, mul_one]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast this)
  exact ⟨LinearIsometry.toLinearIsometryEquiv ⟨R, nR⟩ rfl, fun x => key x⟩

theorem par_par (V : T.L) : T.par (T.par V) = V := by
  rw [Theory.par, ← Module.End.mul_apply, ← map_mul]
  have : ((-1, -1) : SL2 × SL2) * (-1, -1) = 1 := by ext <;> simp
  rw [this]; simp

end kernel

end LatticeDag.Xi
