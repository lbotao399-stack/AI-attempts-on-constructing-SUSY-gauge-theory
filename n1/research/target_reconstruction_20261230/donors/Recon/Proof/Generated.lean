import Recon.Proof.Rotations

/-! # The node `Generated`

`Bᴴ B` is diagonal in a unitary frame `V` of determinant one. So `B V = K D` with `K` unitary and `D` a boost along the third axis. -/

noncomputable section

open scoped ComplexConjugate

open Complex Matrix GoT LatticeDag LatticeDag.FieldNodes

namespace Recon

/-- A frame of determinant one in which `Bᴴ B` is diagonal. -/
theorem exists_frame_diag (B : SL2) : ∃ (V : SL2) (a b : ℝ), V.1 ∈ unitaryGroup (Fin 2) ℂ ∧ (B * V).1ᴴ * (B * V).1 = !![(a : ℂ), 0; 0, (b : ℂ)] := by
  have H : (B.1ᴴ * B.1).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self _
  set U : M2 := (H.eigenvectorUnitary : M2)
  have uU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp H.eigenvectorUnitary.2
  have uU' : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp H.eigenvectorUnitary.2
  have sp : star U * (B.1ᴴ * B.1) * U = diagonal (RCLike.ofReal ∘ H.eigenvalues) := by
    simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] using! H.conjStarAlgAut_star_eigenvectorUnitary
  -- a phase on the second column
  have d1 : conj U.det * U.det = 1 := by
    have := congrArg Matrix.det uU
    rwa [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, Matrix.det_one] at this
  set d := U.det
  let P : M2 := !![1, 0; 0, conj d]
  have hP : P * Pᴴ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two, d1]
  let V : SL2 := ⟨U * P, by rw [Matrix.det_mul]; simp only [P, Matrix.det_fin_two_of]; linear_combination d1⟩
  refine ⟨V, H.eigenvalues 0, H.eigenvalues 1, Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · change (U * P) * star (U * P) = 1
    rw [Matrix.star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P, Matrix.star_eq_conjTranspose P, hP, Matrix.one_mul, uU']
  · change (B.1 * (U * P))ᴴ * (B.1 * (U * P)) = _
    have : (B.1 * (U * P))ᴴ * (B.1 * (U * P)) = Pᴴ * (star U * (B.1ᴴ * B.1) * U) * P := by
      simp only [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
    rw [this, sp]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
    linear_combination (H.eigenvalues 1 : ℂ) * d1

theorem generated : Generated := by
  intro P hu hb hm B
  obtain ⟨V, a, b, uV, e⟩ := exists_frame_diag B
  have ab : a * b = 1 := by
    have := congrArg Matrix.det e
    rw [Matrix.det_mul, Matrix.det_conjTranspose, (B * V).2, Matrix.det_fin_two_of] at this
    simp at this; exact_mod_cast this.symm
  have a0 : 0 < a := by
    have pos (M : M2) (h : Mᴴ * M = !![(a : ℂ), 0; 0, (b : ℂ)]) : 0 ≤ a := by
      have h := congrArg Complex.re (congrFun (congrFun h 0) 0)
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h
      rw [← h]; nlinarith [sq_nonneg (M 0 0).re, sq_nonneg (M 0 0).im, sq_nonneg (M 1 0).re, sq_nonneg (M 1 0).im]
    refine lt_of_le_of_ne (pos _ e) fun h => ?_
    rw [← h] at ab; simp at ab
  obtain ⟨s, s0, rfl⟩ : ∃ s : ℝ, 0 < s ∧ a = s ^ 2 := ⟨√a, Real.sqrt_pos.mpr a0, (Real.sq_sqrt a0.le).symm⟩
  have sc : (s : ℂ) ≠ 0 := by exact_mod_cast s0.ne'
  obtain rfl : b = (s⁻¹) ^ 2 := by field_simp; linarith
  let D : SL2 := ⟨!![(s : ℂ), 0; 0, (s : ℂ)⁻¹], by simp [Matrix.det_fin_two, sc]⟩
  let E : SL2 := ⟨!![(s : ℂ)⁻¹, 0; 0, (s : ℂ)], by simp [Matrix.det_fin_two, sc]⟩
  have ED : E * D = 1 := by
    apply Subtype.ext
    change !![(s : ℂ)⁻¹, 0; 0, (s : ℂ)] * !![(s : ℂ), 0; 0, (s : ℂ)⁻¹] = (1 : M2)
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sc]
  have hD : D.1 = boost 2 ((2 * Real.log s : ℝ) : ℂ) := by
    have x : ((2 * Real.log s : ℝ) : ℂ) / 2 = (Real.log s : ℂ) := by push_cast; ring
    rw [Plane.boost2, x, Complex.cosh_add_sinh, Complex.cosh_sub_sinh, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
      Real.exp_neg, Real.exp_log s0]
    simp [D]
  have uK : (B * V * E).1 ∈ unitaryGroup (Fin 2) ℂ := by
    refine Matrix.mem_unitaryGroup_iff'.mpr ?_
    change ((B * V).1 * E.1)ᴴ * ((B * V).1 * E.1) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (B * V).1, e]
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  have uV' : (V⁻¹).1 ∈ unitaryGroup (Fin 2) ℂ := by
    have i : (V⁻¹).1 = star V.1 := by
      calc (V⁻¹).1 = (V⁻¹).1 * (V.1 * star V.1) := by rw [Matrix.mem_unitaryGroup_iff.mp uV, Matrix.mul_one]
        _ = (V⁻¹ * V).1 * star V.1 := by rw [← Matrix.mul_assoc]; rfl
        _ = _ := by rw [inv_mul_cancel]; exact Matrix.one_mul _
    rw [i]; exact Unitary.star_mem uV
  have q : B = B * V * E * D * V⁻¹ := by
    rw [mul_assoc (B * V) E D, ED, mul_one, mul_inv_cancel_right]
  rw [q]
  exact hm _ _ (hm _ _ (hu _ uK) (hb 2 _ D hD)) (hu _ uV')

end Recon
