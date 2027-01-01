import ChargeLimit.Bulk.Mean

/-! An explicit mean-action scale goes to zero for arbitrarily fast or slow divergence of the bare coupling. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Minor (fermionic bosonic loss)
open Force (action faces)
variable {N : ℕ+} {β r t d A B K C z a b q : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}

def scale (H : Estimates c) (N : ℕ+) (β : ℝ) :=
  2 * (charge H N β + count N) / (β * count N)

def envelope (H : Estimates c) (β : ℝ) :=
  2 * (2 * H.K + 72 * Real.log 2 + 1) / β + 12 * (Real.log β / β)

lemma Vpos (N : ℕ+) : 0 < (count N:ℝ) := Nat.cast_pos.mpr (count_pos _)

lemma Vone (N : ℕ+) : 1 ≤ (count N:ℝ) := by exact_mod_cast count_pos N

lemma scale_le (H : Estimates c) (N : ℕ+) (hb : 1 ≤ β) : scale H N β ≤ envelope H β := by
  have hv := Vpos N
  have hp := zero_lt_one.trans_le hb
  rw [scale,envelope,div_le_iff₀ (mul_pos hp hv),charge]
  have hf := mul_le_mul_of_nonneg_left (Vone N) (Real.log_nonneg hb)
  field_simp
  linarith only [hf]

lemma envelope_limit (H : Estimates c) : Tendsto (envelope H) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h' : Tendsto (fun x : ℝ => 2 * (2 * H.K + 72 * Real.log 2 + 1) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  unfold envelope
  simpa only [mul_zero,add_zero] using h'.add (h.const_mul 12)

end ChargeLimit.Bulk
