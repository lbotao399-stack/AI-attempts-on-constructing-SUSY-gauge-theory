import ChargeLimit.FlatPressure.Exponential

/-! Signed slopes at the same barrier. The minorant may be negative for some fields. -/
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

lemma upper_line (H : Estimates c) (N : ℕ+) (hc : IsCutoff c) (hb : 2*H.threshold ≤ β)
    (hr : 0 ≤ r) : (∫ U, line H β r U ∂gaugeMeasure (N*2)) ≤ bosonic N β c := by
  rw [average H N β r hc]
  have he := (Bulk.moment H N hc hb).trans (Minor.comparison N β hc).2
  linarith only [mul_le_mul_of_nonneg_left he hr]

lemma lower_line (H : Estimates c) (N : ℕ+) (hc : IsCutoff c) (hb : 2*H.threshold ≤ β)
    (hr : r ≤ 0) : bosonic N β c ≤ ∫ U, line H β r U ∂gaugeMeasure (N*2) := by
  rw [average H N β r hc]
  have he := (Bulk.moment H N hc hb).trans (Minor.comparison N β hc).2
  linarith only [mul_le_mul_of_nonpos_left he hr]

lemma upper (H : Estimates c) (hc : IsCutoff c) (hb : 2*H.threshold ≤ β)
    (hm : m ∈ Icc (0:ℝ) 1) (hr : 0 ≤ r) (hl : r ≤ 1) (ha : 0 ≤ a)
    (he : ∀ U : GaugeField (N*2), Paper.Regular (fermionLinks U) →
      vacuum (opposite N) (fermionLinks U) m ≤ a * Real.exp (r*(tilt β U - charge H N β))) :
    partition N β c m ≤ a * bosonic N β c := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (upper_line H N hc hb hr) ha)
  rw [← integral_const_mul]
  refine integral_mono (MassBound.integrable_marginal N β hc hm)
    ((integrable H N β r hc).const_mul _) fun U => ?_
  rw [line_eq,marginal]
  by_cases hu : wilsonWeight β c U = 0
  · simp [hu]
  rw [← mul_assoc a,mul_comm _ (wilsonWeight β c U)]
  refine mul_le_mul_of_nonneg_left ?_ ((wilsonFamily N β hc).nonneg U)
  exact (he U ((wilsonFamily N β hc).regular U hu)).trans
    (mul_le_mul_of_nonneg_left (upper_exp hr hl _) ha)

end ChargeLimit.FlatPressure
