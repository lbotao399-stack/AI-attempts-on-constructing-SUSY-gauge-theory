import ChargeLimit.FlatPressure.Comparison

/-! Center the physical action cost at the expected-action upper bound without changing either partition function. -/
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

lemma lower (H : Estimates c) (hc : IsCutoff c) (hb : 2*H.threshold ≤ β)
    (hm : m ∈ Icc (0:ℝ) 1) (hr : r ≤ 0) (ha : 0 ≤ a)
    (he : ∀ U : GaugeField (N*2), Paper.Regular (fermionLinks U) →
      a * Real.exp (r*(tilt β U - charge H N β)) ≤ vacuum (opposite N) (fermionLinks U) m) :
    a * bosonic N β c ≤ partition N β c m := by
  refine (mul_le_mul_of_nonneg_left (lower_line H N hc hb hr) ha).trans ?_
  rw [← integral_const_mul]
  refine integral_mono ((integrable H N β r hc).const_mul _)
    (MassBound.integrable_marginal N β hc hm) fun U => ?_
  rw [line_eq,marginal]
  by_cases hu : wilsonWeight β c U = 0
  · simp [hu]
  rw [← mul_assoc a,mul_comm _ (wilsonWeight β c U)]
  refine mul_le_mul_of_nonneg_left ?_ ((wilsonFamily N β hc).nonneg U)
  exact (mul_le_mul_of_nonneg_left (lower_exp hr _) ha).trans
    (he U ((wilsonFamily N β hc).regular U hu))

def coefficient : ℝ := 1920 * 10^21

def slope (L : ℕ+) (β : ℝ) := coefficient * (L.val:ℝ)^2 / β

def allowance (H : Estimates c) (N L : ℕ+) (β : ℝ) :=
  FlatDet.cost N L (2 * charge H N β / β)

lemma slope_nn (L : ℕ+) (hb : 0 < β) : 0 ≤ slope L β := by
  unfold slope coefficient
  positivity

lemma center_eq (H : Estimates c) (L : ℕ+) (hb : 0 < β) (U : GaugeField (N*2)) :
    FlatDet.cost N L (Force.action U) =
      allowance H N L β + slope L β * (tilt β U - charge H N β) := by
  unfold allowance FlatDet.cost slope coefficient tilt
  field_simp
  ring

end ChargeLimit.FlatPressure
