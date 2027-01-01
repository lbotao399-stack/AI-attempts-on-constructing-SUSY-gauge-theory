import ChargeLimit.ScreenJacobi

/-! Differentiation of the nonsingular inverse and the principal logarithm. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {H : ℝ → Matrix I I ℂ}
  {A B C : Matrix I I ℂ} {t : ℝ}

lemma inv_deriv (h : HasDerivAt H A t) (hn : (H t).det ≠ 0) :
    HasDerivAt (fun s => (H s)⁻¹) (-((H t)⁻¹ * A * (H t)⁻¹)) t := by
  have hu := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
  have hv := hasFDerivAt_ringInverse (𝕜:=ℝ) hu.unit
  rw [hu.unit_spec] at hv
  have he : (↑(hu.unit⁻¹) : Matrix I I ℂ) = (H t)⁻¹ := by
    rw [nonsing_inv_eq_ringInverse,← Ring.inverse_unit,hu.unit_spec]
  rw [he] at hv
  simp only [nonsing_inv_eq_ringInverse] at hv ⊢
  exact hv.comp_hasDerivAt t h

lemma log_deriv (h : HasDerivAt H A t) (hn : (H t).det ∈ Complex.slitPlane) :
    HasDerivAt (fun s => Complex.log (H s).det) (((H t)⁻¹ * A).trace) t := by
  convert! (det_deriv h).clog_real hn using 1
  rw [inv_def,Ring.inverse_eq_inv,smul_mul_assoc,trace_smul,smul_eq_mul,div_eq_mul_inv,mul_comm]

end ChargeLimit.Screening
