import ChargeLimit.FlatPressure.Center

/-! Explicit finite-volume bounds on the original comparison integrals. Only the upper bound needs a small enough slope. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatPressure

open Bulk (count Estimates tilt charge barrier)
open FlatDet (above below tax reference vacuum)
open MassBound (partition marginal)
open Minor (fermionic bosonic)
variable {N L : ℕ+} {β r m x y u d a b s K : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}

theorem partition_upper (H : Estimates c) (hc : IsCutoff c) (hb : 2*H.threshold ≤ β)
    (hn : L.val ≤ N.val) (hs : slope L β ≤ 1) (hm : m ∈ Icc (0:ℝ) 1) :
    partition N β c m ≤
      Real.exp (allowance H N L β) * reference (opposite N) m * bosonic N β c := by
  have hp := (Bulk.half_beta H hb).1
  refine upper H hc hb hm (slope_nn _ hp) hs
    (mul_nonneg (Real.exp_pos _).le (FlatDet.reference_nn _ _)) ?_
  intro U hu
  refine (above (opposite N) hu hm.1 hm.2 hn).trans_eq ?_
  rw [center_eq H L hp,Real.exp_add]
  ring

theorem partition_lower (H : Estimates c) (hc : IsCutoff c) (hb : 2*H.threshold ≤ β)
    (hn : L.val ≤ N.val) (hm : m ∈ Ioc (0:ℝ) 1) :
    Real.exp (-(tax m * allowance H N L β)) * reference (opposite N) m * bosonic N β c ≤
      partition N β c m := by
  have hp := (Bulk.half_beta H hb).1
  have hr := neg_nonpos.mpr (mul_nonneg (FlatDet.tax_nn m) (slope_nn L hp))
  refine lower H hc hb ⟨hm.1.le,hm.2⟩ hr
    (mul_nonneg (Real.exp_pos _).le (FlatDet.reference_nn _ _)) ?_
  intro U hu
  refine le_trans (le_of_eq ?_) (below (opposite N) hu hm.1 hm.2 hn)
  rw [center_eq H L hp,mul_right_comm,← Real.exp_add]
  congr 2
  ring

end ChargeLimit.FlatPressure
