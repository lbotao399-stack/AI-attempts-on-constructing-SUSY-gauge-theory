import ChargeCalibration.FrameChange

namespace ChargeCalibration
open GoT

/-- A coordinate line in the physical Euclidean space of the spin frame. -/
noncomputable def line (x : E4) (μ : Fin 4) (t : ℝ) : E4 :=
  x + t • EuclideanSpace.single μ 1

/-- Radial part of the separated free B1,B2 kernel. The complex
prefactor of this pair will be kept outside the derivative. -/
noncomputable def radial (x : E4) : ℝ := (‖x‖^6)⁻¹
noncomputable def slope (x : E4) (μ : Fin 4) : ℝ := -6 * x μ / ‖x‖^8

theorem radial_derivative {x : E4} (hx : x ≠ 0) (μ : Fin 4) :
    HasDerivAt (fun t => radial (line x μ t)) (slope x μ) 0 := by
  have ha : HasDerivAt (line x μ) (EuclideanSpace.single μ 1) 0 := by
    simpa only [line, one_smul, zero_add] using
      (hasDerivAt_const (0 : ℝ) x).add
        ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single μ (1 : ℝ)))
  have hi : line x μ 0 = x := by simp [line]
  have hp : ‖line x μ 0‖ ^ 2 ≠ 0 := by
    rw [hi]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  have h := (ha.norm_sq.pow 3).inv (pow_ne_zero 3 hp)
  rw [hi, EuclideanSpace.inner_single_right] at h
  simp only [radial, show ∀ r : ℝ, r^6 = (r^2)^3 from fun r => by ring]
  convert h using 1
  norm_num [slope]
  have hn := norm_ne_zero_iff.mpr hx
  field_simp
  ring

noncomputable def contracted (x : E4) : ℂ :=
  ∑ μ, literalT μ 0 1 * (slope x μ : ℂ)

theorem contracted_re (x : E4) : (contracted x).re = 6 * x 0 / ‖x‖^8 := by
  have h (f : Fin 4 → ℝ) :
      (∑ μ, literalT μ 0 1 * (f μ : ℂ)).re = -f 0 := by
    norm_num [Fin.sum_univ_four, literal_eq, tm, pauli, dotted, Matrix.mul_apply,
      Matrix.one_apply, Fin.sum_univ_two, show (2:Fin 4) ≠ 0 by decide,
      show (3:Fin 4) ≠ 0 by decide, Complex.mul_re]
  rw [contracted, h, slope]
  ring

end ChargeCalibration

#print axioms ChargeCalibration.radial_derivative
#print axioms ChargeCalibration.contracted_re
