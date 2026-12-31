import ChargeLimit.MassFloor

/-! Comparison at a fixed multiple of N⁻². This mass restores the
usual volume power in the insertion prices if its ratio stays bounded. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor Contact ChargeLimit.Finite MeasureTheory Filter
open scoped Topology SchwartzMap
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}
open Pressure

def window (N : ℕ+) (b : ℝ) := ((b * (N:ℝ))⁻¹)^2

lemma period_one (N : ℕ+) : 1 ≤ (N:ℝ) := by exact_mod_cast N.property

lemma in_window (N : ℕ+) {b : ℝ} (hb : 1 ≤ b) :
    (b * (N:ℝ))⁻¹ ∈ Set.Ioc (0:ℝ) 1 := by
  have he := one_le_mul_of_one_le_of_one_le hb (period_one N)
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le he),inv_le_one_of_one_le₀ he⟩

lemma window_rate (N : ℕ+) {b : ℝ} (hb : 1 ≤ b) :
    (window N b)^2 * rate N ≤ 3/98 := by
  have hp := zero_lt_one.trans_le hb
  have hn := zero_lt_one.trans_le (period_one N)
  have he : (window N b)^2 * rate N = (3/98) / b^4 := by
    unfold window rate
    field_simp
  rw [he]
  exact div_le_self (by norm_num) (one_le_pow₀ hb)

theorem window_upper (N : ℕ+) (β : ℝ) (hc : IsCutoff c) {b : ℝ} (hb : 1 ≤ b)
    (Z : MatrixZ) (l : Fin k → Paper.Field) :
    optimal N β c Z l ≤ ratio N β c (window N b) * (b^2)^k * bill (N:ℝ) Z l := by
  have he := in_window N hb
  have hn := (zero_le_one.trans (period_one N))
  refine (upper hc he).trans ?_
  rw [offer,window,inv_inv,mul_assoc]
  exact mul_le_mul_of_nonneg_left (bill_le (mul_nonneg (zero_le_one.trans hb) hn)
    hb hn le_rfl Z l) (zero_le_one.trans (range_ratio N β hc (allowed he.1 he.2)).1)

end ChargeLimit.MassBound
