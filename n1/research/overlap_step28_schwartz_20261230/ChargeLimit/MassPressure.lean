import ChargeLimit.MassGap
import ChargeLimit.MassPhysical
import ChargeLimit.PressureGap

/-! A pointwise exponential gap between any two distinct comparison
masses. The constants do not depend on the gauge field or coupling. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor Contact ChargeLimit.Finite MeasureTheory Filter
open scoped Topology SchwartzMap
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}
open Pressure

lemma size_charge (A : FieldOp N) : Pressure.size (C N * A) = Pressure.size A := by
  rw [Pressure.size_trace,Pressure.size_trace,star_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (star (C N)),charge_unit,Matrix.one_mul]

theorem vacuum_gap (cut : Lattice N) (V : GaugeField N) (hv : Paper.Regular V)
    (hN : 3 ≤ N.val) {s m : ℝ} (hs : 0 ≤ s) (ht : s ≤ m) (hl : m ≤ 1) :
    ‖gluinoIntegral cut V s 0‖ * Real.exp ((m^2-s^2) * rate N) ≤
      ‖gluinoIntegral cut V m 0‖ := by
  refine le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (norm_nonneg _) ?_
  rw [mul_pow,← physical_weight cut V hv,← physical_weight cut V hv,← Real.exp_nat_mul]
  refine le_trans ?_ (weight_gap hs ht hl (C N * overlap cut V))
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  rw [size_charge]
  have he : 4 * rate N ≤ Fintype.card (Component N) - Pressure.size (overlap cut V) :=
    by linarith [overlap_loss cut V hv hN]
  calc
    _ = (m^2-s^2) * (4 * rate N) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by nlinarith)

end ChargeLimit.MassBound
