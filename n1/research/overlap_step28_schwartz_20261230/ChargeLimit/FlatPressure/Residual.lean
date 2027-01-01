import ChargeLimit.FlatPressure.Partition

/-! Absorb the finite-volume logarithm even if beta grows faster than every exponential of the volume. -/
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

lemma width_pos (L : ℕ+) : (0:ℝ) < L.val := FlatGauge.positive L

lemma width_ge (L : ℕ+) : (1:ℝ) ≤ L.val := by exact_mod_cast L.pos

lemma fits (h : L.val ≤ N.val) : (L.val:ℝ) ≤ count N := by
  have hn := width_ge N
  have hh : (L.val:ℝ) ≤ N.val := by exact_mod_cast h
  rw [count,Nat.cast_pow]
  exact hh.trans (le_self_pow₀ hn (by decide))

lemma slack (h : (L.val:ℝ)^3 ≤ β) : 1 ≤ β/(L.val:ℝ)^3 :=
  (one_le_div (pow_pos (width_pos _) _)).mpr h

lemma residual_log (hn : L.val ≤ N.val) (hb : (L.val:ℝ)^3 ≤ β) :
    Real.log β ≤ 4 * count N * (β/(L.val:ℝ)^3) := by
  have hs := slack hb
  have hp := width_pos L
  have hu := zero_lt_one.trans_le hs
  have ht := Real.log_le_sub_one_of_pos hu
  rw [Real.log_div ((by positivity : 0 < (L.val:ℝ)^3).trans_le hb).ne'
    (pow_pos hp _).ne',Real.log_pow] at ht
  norm_num at ht
  have hw := fits hn
  have he := (width_ge L).trans hw
  have ha := le_mul_of_one_le_right (Bulk.Vpos N).le hs
  have hd := le_mul_of_one_le_left hu.le he
  linarith only [ht,Real.log_le_sub_one_of_pos hp,hw,ha,hd]

def factor (H : Estimates c) := 2*H.K + 72*Real.log 2

lemma factor_nn (H : Estimates c) : 0 ≤ factor H := by
  have hp := H.pos
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold factor
  positivity

end ChargeLimit.FlatPressure
