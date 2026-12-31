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
  have ha := ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single μ (1 : ℝ))).const_add x
  have hi : x + (0 : ℝ) • EuclideanSpace.single μ (1 : ℝ) = x := by simp
  have hp : ‖x + (0 : ℝ) • EuclideanSpace.single μ (1 : ℝ)‖ ^ 2 ≠ 0 := by
    rw [hi]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  have h := (ha.norm_sq.pow 3).inv (pow_ne_zero 3 hp)
  simp only [Pi.pow_apply, hi, one_smul, EuclideanSpace.inner_single_right,
    starRingEnd_apply, star_trivial, one_mul, Nat.cast_ofNat, Nat.reduceSub] at h
  have hslope : -(3 * (‖x‖ ^ 2) ^ 2 * (2 * x μ)) / ((‖x‖ ^ 2) ^ 3) ^ 2 = slope x μ := by
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    unfold slope
    field_simp [hn]
    ring
  rw [hslope] at h
  have hfun : ((fun x_1 : ℝ => ‖x + x_1 • EuclideanSpace.single μ (1 : ℝ)‖ ^ 2) ^ 3)⁻¹ =
      fun t => radial (line x μ t) := by
    funext t
    simp only [Pi.inv_apply, Pi.pow_apply, radial, line]
    ring_nf
  rw [hfun] at h
  exact h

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

