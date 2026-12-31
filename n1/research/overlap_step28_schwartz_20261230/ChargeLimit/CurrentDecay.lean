import ChargeLimit.CurrentWindow

/-! The degree-six spatial majorant has cost h^(-3) in three
dimensions. The integration bound is valid for an arbitrary profile. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}
variable {N : ℕ} {R B C D J : ℝ}
variable {χ ζ : Profile} {j : Current} {H : ℝ → ℝ}

def integrand (z : Space) : ℝ := ((1+‖z‖)^6)⁻¹

def cost := ∫ z, integrand z

lemma decay_integrable : Integrable integrand := by
  have hi := integrable_one_add_norm (E:=Space) (μ:=volume) (r:=6)
    (by norm_num [Space])
  refine hi.congr (Eventually.of_forall fun z => ?_)
  dsimp [integrand]
  rw [Real.rpow_neg (by positivity)]
  norm_cast

lemma cost_pos : 0 ≤ cost := integral_nonneg fun z => by unfold integrand; positivity

lemma decay_point (hh : 0 < h) (z : Space) :
    C / (R^2 * (h+‖h • z‖)^6) = C / (R^2 * h^6) * integrand z := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh,
    show h + h * ‖z‖ = h * (1+‖z‖) by ring,mul_pow]
  simp only [integrand,div_eq_mul_inv,mul_inv,mul_assoc]

theorem decay_bound {u : Profile} (hh : 0 < h)
    (hb : ∀ z, |u z| ≤ C / (R^2 * (h+‖z‖)^6)) :
    |∫ z, u z| ≤ (C * cost) * h⁻¹^3 / R^2 := by
  have he : |∫ z, u (h • z)| ≤ C / (R^2 * h^6) * cost := by
    rw [← Real.norm_eq_abs,cost,← integral_const_mul]
    refine norm_integral_le_of_norm_le (decay_integrable.const_mul _)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,← decay_point hh]
    exact hb _
  rw [volume_scale u hh,abs_mul,abs_of_pos (pow_pos hh _)]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ h^3)).trans_eq ?_
  by_cases hr : R = 0
  · simp [hr]
  field_simp

end ChargeLimit.VacuumSign
