import ChargeLimit.PressureDet

/-! Determinant monotonicity for arbitrary positive semidefinite
matrices. The argument with a singular lower endpoint is separate. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}

lemma det_one_add {A : Matrix n n ℂ} (h : A.PosSemidef) : 1 ≤ (1 + A).det := by
  let e := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) h.isHermitian.eigenvectorUnitary
  let f : n → ℂ := fun i => h.isHermitian.eigenvalues i
  have he : A = e (Matrix.diagonal f) := h.isHermitian.spectral_theorem
  have h1 : 1 + A = e (Matrix.diagonal (1+f)) := by
    have hd : Matrix.diagonal (1 + f) = Matrix.diagonal (1 : n → ℂ) + Matrix.diagonal f :=
      (Matrix.diagonal_add (1 : n → ℂ) f).symm
    rw [hd,Matrix.diagonal_one',map_add,map_one,← he]
  rw [h1,Matrix.det_map,Matrix.det_diagonal]
  refine Finset.one_le_prod (fun i _ => ?_)
  rw [Pi.add_apply,Pi.one_apply,le_add_iff_nonneg_right]
  unfold f
  exact_mod_cast h.eigenvalues_nonneg i

theorem det_mono {A B : Matrix n n ℂ} (ha : A.PosSemidef) (hb : (B-A).PosSemidef) :
    A.det ≤ B.det := by
  by_cases h : A.det = 0
  · have hh := (hb.add ha).det_nonneg
    rwa [sub_add_cancel,← h] at hh
  have hp := ha.posDef_iff_det_ne_zero.mpr h
  obtain ⟨R,hr⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
  have he : B = A * (1 + A⁻¹ * star R * R) := by
    rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),Matrix.one_mul,← hr]
    abel
  rw [he,Matrix.det_mul,Matrix.det_one_add_mul_comm,← Matrix.mul_assoc]
  apply le_mul_of_one_le_right ha.det_nonneg
  exact det_one_add (hp.inv.posSemidef.mul_mul_conjTranspose_same R)

lemma norm_mono {A B : Matrix n n ℂ} (ha : A.PosSemidef) (hb : (B-A).PosSemidef) :
    ‖A.det‖ ≤ ‖B.det‖ := by
  have h := det_mono ha hb
  have hz {z : ℂ} (h : 0 ≤ z) : ‖z‖ = z.re := by
    have he : (z.re : ℂ) = z := Complex.ext rfl (Complex.le_def.mp h).2
    exact (congrArg norm he).symm.trans (Complex.norm_of_nonneg (Complex.le_def.mp h).1)
  rw [hz ha.det_nonneg,hz (ha.det_nonneg.trans h)]
  exact (Complex.le_def.mp h).1

end ChargeLimit.MassBound
