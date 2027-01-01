import ChargeLimit.FlatDet.Pointwise
import ChargeLimit.MassPartition

/-! A common affine function of the known exponential barrier gives a majorant for positive powers and a minorant for negative powers. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatPressure

open Bulk (count Estimates tilt charge barrier)
open FlatDet (above below tax reference vacuum cost)
open MassBound (partition marginal)
open Minor (fermionic bosonic)
variable {N L : ℕ+} {β r m x y u d a b s K : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}

lemma upper_exp (hr : 0 ≤ r) (hl : r ≤ 1) (x : ℝ) :
    Real.exp (r*x) ≤ (1-r) + r*Real.exp x := by
  have hh := convexOn_exp.2 (mem_univ 0) (mem_univ x) (sub_nonneg.mpr hl) hr (sub_add_cancel 1 r)
  simpa using hh

lemma lower_exp (hr : r ≤ 0) (x : ℝ) :
    (1-r) + r*Real.exp x ≤ Real.exp (r*x) := by
  linarith only [mul_le_mul_of_nonpos_left (Real.add_one_le_exp x) hr,
    Real.add_one_le_exp (r*x)]

def line (H : Estimates c) (β r : ℝ) (U : GaugeField (N*2)) :=
  (1-r) * wilsonWeight β c U + r * barrier H β U

lemma line_eq (H : Estimates c) (β r : ℝ) (U : GaugeField (N*2)) :
    line H β r U =
      ((1-r) + r * Real.exp (tilt β U - charge H N β)) * wilsonWeight β c U := by
  rw [line,barrier,add_mul,mul_assoc]

lemma integrable (H : Estimates c) (N : ℕ+) (β r : ℝ) (hc : IsCutoff c) :
    Integrable (line H β r) (gaugeMeasure (N*2)) :=
  ((Minor.pure_integrable N β hc).const_mul (1-r)).add
    (((Bulk.barrier_cont H β hc N).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul r)

lemma average (H : Estimates c) (N : ℕ+) (β r : ℝ) (hc : IsCutoff c) :
    (∫ U, line H β r U ∂gaugeMeasure (N*2)) = (1-r) * bosonic N β c +
      r * ∫ U, barrier H β U ∂gaugeMeasure (N*2) := by
  unfold line
  rw [integral_add ((Minor.pure_integrable N β hc).const_mul (1-r))
    (((Bulk.barrier_cont H β hc N).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul r),integral_const_mul,integral_const_mul]
  rfl

end ChargeLimit.FlatPressure
