import ChargeLimit.MassRatio

/-! A target ratio determines the comparison mass uniquely. A bounded
ratio forces the mass to go to zero at least as fast as N⁻². -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor Contact ChargeLimit.Finite MeasureTheory Filter
open scoped Topology SchwartzMap
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}
open Pressure

theorem log_gap (hN : 3 ≤ N.val) (β : ℝ) (hc : IsCutoff c) {s m : ℝ}
    (hs : 0 ≤ s) (ht : s ≤ m) (hl : m ≤ 1) :
    (m^2-s^2) * rate N ≤ Real.log (ratio N β c m) - Real.log (ratio N β c s) := by
  have hp := zero_lt_one.trans_le (range_ratio N β hc ⟨hs,ht.trans hl⟩).1
  have he := Real.log_le_log (mul_pos hp (Real.exp_pos _)) (ratio_gap hN β hc hs ht hl)
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp] at he
  exact le_sub_iff_add_le'.mpr he

theorem required_scale (hN : 3 ≤ N.val) (β : ℝ) (hc : IsCutoff c) {m b : ℝ}
    (hm : m ∈ Set.Icc (0:ℝ) 1) (hb : ratio N β c m ≤ b) :
    m * (N:ℝ)^2 ≤ Real.sqrt (98/3 * Real.log b) := by
  have he := Real.log_le_log (Real.exp_pos _) ((ratio_lower hN β hc hm).trans hb)
  rw [Real.log_exp,rate] at he
  exact Real.le_sqrt_of_sq_le (by linarith)

theorem unique_mass (hN : 3 ≤ N.val) (β : ℝ) (hc : IsCutoff c)
    {b : ℝ} (hb : b ∈ Set.Ioc 1 (loss N β c)) :
    ∃! m, m ∈ Set.Ioc (0:ℝ) 1 ∧ ratio N β c m = b := by
  obtain ⟨m,hm,rfl⟩ := interpolate N β hc hb
  exact ⟨m,⟨hm,rfl⟩,fun s hs => (ratio_strict hN β hc).injOn
    ⟨hs.1.1.le,hs.1.2⟩ ⟨hm.1.le,hm.2⟩ hs.2⟩

end ChargeLimit.MassBound
