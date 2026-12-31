import ChargeCalibration.FreeKernel

namespace ChargeCalibration
open GoT

noncomputable def numerator (x : E4) : M2 := ∑ μ, (x μ : ℂ) • literalT μ

theorem spin_determinant (x : E4) : (numerator x).det = (‖x‖ : ℂ)^2 := by
  have hn : ‖x‖^2 = ∑ μ, (x μ)^2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [Real.norm_eq_abs]
  rw [← Complex.ofReal_pow, hn, Matrix.det_fin_two]
  norm_num [numerator, Fin.sum_univ_four, literal_eq, tm, pauli, dotted, Matrix.mul_apply,
    Matrix.one_apply, Fin.sum_univ_two, show (2:Fin 4) ≠ 0 by decide,
    show (3:Fin 4) ≠ 0 by decide, Matrix.smul_apply]
  ring_nf
  norm_num [Complex.I_sq]
  ring

/-- The plus-to-minus Weyl block in field order. -/
noncomputable def crossPair (κ : ℝ) (x : E4) : M2 :=
  ((-κ / ‖x‖^4 : ℝ) : ℂ) • numerator x

/-- Wick signs for X1 X2 X3 X4. Each intersite contraction is
color diagonal and both pairs must have the same color. -/
noncomputable def bilinearPair (K : M2) : ℂ :=
  ∑ _ : Fin 3, (-K 0 0 * K 1 1 + K 0 1 * K 1 0)

theorem paired_det (K : M2) : bilinearPair K = -3 * K.det := by
  rw [bilinearPair, Matrix.det_fin_two, Fin.sum_univ_three]
  ring

theorem wick_radial (κ : ℝ) (x : E4) :
    bilinearPair (crossPair κ x) = (-3 * (κ : ℂ)^2) * (radial x : ℂ) := by
  rw [paired_det, crossPair, Matrix.det_smul, spin_determinant, radial]
  by_cases hx : x = 0
  · simp [hx]
  have hn := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  simp only [Fintype.card_fin, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_inv, Complex.ofReal_pow]
  field_simp
  ring

end ChargeCalibration

#print axioms ChargeCalibration.spin_determinant
#print axioms ChargeCalibration.paired_det
#print axioms ChargeCalibration.wick_radial
