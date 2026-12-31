import ChargeLimit.MassPhysical
import ChargeLimit.MassHadamard
import ChargeLimit.MinorCover

/-! Retain the massive vacuum factor for every priced polynomial.
The massless numerator has neither been changed nor divided by a
field-dependent Pfaffian. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor Contact

theorem test {A : FieldOp N} {t b : ℝ} (ht : 0 < t) (hl : t ≤ 1) (hb : 0 ≤ b)
    (ha : Aᵀ = -A) (h : ‖A‖ ≤ 1) (hw : weight (t^2) A ≤ b^4) :
    Tested A t⁻¹ 1 b := by
  refine ⟨(inv_pos.mpr ht).le,hb,fun v => ?_⟩
  rw [one_mul]
  exact products ht hl hb ha h hw v

theorem compare_reading (cut : Lattice N) (U : GaugeField N) (hu : Paper.Regular U)
    {t r : ℝ} (ht : 0 < t) (hl : t ≤ 1) {X : Grassmann N} (hx : Cover X r t⁻¹) :
    ‖reading cut U X / massIntegral N‖ ≤ ‖gluinoIntegral cut U (t^2) 0‖ * r := by
  obtain ⟨ha,h⟩ := massless_bound cut U hu
  have he := test ht hl (norm_nonneg _) ha h (physical_weight cut U hu _).le
  have hb := (hx.along he).bound
  rw [one_mul] at hb
  exact hb

end ChargeLimit.MassBound
