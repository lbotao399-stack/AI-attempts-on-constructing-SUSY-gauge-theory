import ChargeLimit.FlatPressure.Length

/-! Optimize the integer interpolation and keep an explicit bound with no condition relating log beta and volume. -/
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

lemma coefficient_ge : 1 ≤ coefficient := by norm_num [coefficient]

lemma slope_limit (hb : coefficient^3 ≤ β) (hl : (L.val:ℝ) ≤ root β) :
    slope L β ≤ 1 := by
  have hx := width_pos L
  have hp : 0 < β := (pow_pos (zero_lt_one.trans_le coefficient_ge) 3).trans_le hb
  rw [slope,div_le_iff₀ hp,one_mul]
  refine (mul_le_mul (big hb) (pow_le_pow_left₀ hx.le hl 2)
    (sq_nonneg _) (hx.le.trans hl)).trans_eq ?_
  rw [← pow_succ',cube hp.le]

theorem optimize (H : Estimates c) (N : ℕ+) (hb : coefficient^3 ≤ β) :
    ∃ L : ℕ+, L.val ≤ N.val ∧ slope L β ≤ 1 ∧
      allowance H N L β / count N ≤ 2 * constant H * mesh N β := by
  have ha := coefficient_ge.trans (big hb)
  let x := min (N.val:ℝ) (root β)
  have hx : 1 ≤ x := le_min (width_ge _) ha
  let L : ℕ+ := ⟨⌊x⌋₊,Nat.floor_pos.mpr hx⟩
  have hl : (L.val:ℝ) ≤ x := Nat.floor_le (zero_le_one.trans hx)
  have hl' : x ≤ 2 * (L.val:ℝ) := by
    have he : x < L.val + (1:ℝ) := Nat.lt_floor_add_one x
    linarith only [he,width_ge L]
  have hn : L.val ≤ N.val := Nat.cast_le.mp (hl.trans (min_le_left _ _))
  have he := hl.trans (min_le_right _ _)
  have hp : 0 < β := (pow_pos (zero_lt_one.trans_le coefficient_ge) 3).trans_le hb
  have ht := (pow_le_pow_left₀ (width_pos L).le he 3).trans_eq (cube hp.le)
  refine ⟨L,hn,slope_limit hb he,?_⟩
  refine (div_le_div_of_nonneg_right (rate H hn ht) (Bulk.Vpos N).le).trans ?_
  have hu := reciprocal (L:=L) (N:=N) (zero_lt_one.trans_le ha) hl'
  rw [div_right_comm,mul_div_cancel_right₀ _ (Bulk.Vpos N).ne',div_eq_mul_inv,
    mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hu (constant_pos H).le

end ChargeLimit.FlatPressure
