import ChargeLimit.FlatPressure.Rate

/-! Logarithmic excess over the free Pfaffian after division by the pure Wilson partition. Every logarithm here has a strictly positive argument. -/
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

lemma positive (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (hm : m ∈ Icc (0:ℝ) 1) :
    0 < partition N β c m := by
  have hh := (MassBound.range_ratio N β hc hm).1
  rw [MassBound.ratio,le_div_iff₀ (Minor.comparison N β hc).1,one_mul] at hh
  exact (Minor.comparison N β hc).1.trans_le hh

def excess (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (m : ℝ) :=
  (Real.log (partition N β c m) - Real.log (bosonic N β c) -
    Real.log (reference (opposite N) m)) / count N

lemma log_product (N : ℕ+) (β y : ℝ) (hc : IsCutoff c) (hm : m ∈ Icc (0:ℝ) 1) :
    Real.log (Real.exp y * reference (opposite N) m * bosonic N β c) =
      y + Real.log (reference (opposite N) m) + Real.log (bosonic N β c) := by
  have hp := FlatDet.reference_pos (opposite N) hm.1 hm.2
  have hw := Bulk.pure_pos N β hc
  rw [Real.log_mul (by positivity) hw.ne',Real.log_mul (Real.exp_pos _).ne' hp.ne',Real.log_exp]

lemma upper_log (H : Estimates c) (hc : IsCutoff c) (hb : 2*H.threshold ≤ β)
    (hn : L.val ≤ N.val) (hs : slope L β ≤ 1) (hm : m ∈ Icc (0:ℝ) 1) :
    excess N β c m ≤ allowance H N L β / count N := by
  have he := Real.log_le_log (positive N β hc hm) (partition_upper H hc hb hn hs hm)
  rw [log_product N β _ hc hm] at he
  exact div_le_div_of_nonneg_right (by linarith only [he]) (Bulk.Vpos N).le

lemma lower_log (H : Estimates c) (hc : IsCutoff c) (hb : 2*H.threshold ≤ β)
    (hn : L.val ≤ N.val) (hm : m ∈ Ioc (0:ℝ) 1) :
    -(tax m * (allowance H N L β / count N)) ≤ excess N β c m := by
  have hp := FlatDet.reference_pos (opposite N) hm.1.le hm.2
  have hw := Bulk.pure_pos N β hc
  have he := Real.log_le_log (by positivity) (partition_lower H hc hb hn hm)
  rw [log_product N β _ hc ⟨hm.1.le,hm.2⟩] at he
  rw [← mul_div_assoc,← neg_div]
  exact div_le_div_of_nonneg_right (by linarith only [he]) (Bulk.Vpos N).le

end ChargeLimit.FlatPressure
