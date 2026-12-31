import ChargeLimit.MixingClassify

/-! A nonzero calibrated second coefficient forces unbounded relative normalization along every tested component. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology
namespace ChargeLimit.Mixing
open Ordered Physical LatticeWard Intrinsic
variable {L : Regulators} {B : TestFamily} {D : Data}
variable {z y : ℂ} {p : Slot B} {r : ℕ → ℂ}
variable {G : ℕ → Cube.Normalizer} {N : ℕ+} {Z : Cube.Normalizer}
variable {β : ℝ} {c : SU2 → ℝ} {k : ℕ}
open Finite Contact

variable {a : Runs} {α : Fin 4}

theorem relative_price (h : Cube.Calibration L G) (ha : Valid a)
    (ht : Tendsto (ratio G a α) atTop (𝓝 y)) (hy : y ≠ 0) :
    Tendsto (fun n => Cube.colT G α n / Cube.colS G α n) atTop (𝓝 0) := by
  have he := (Transport.ordered_ratio (ha (Cube.side α))).div ht hy
  rw [zero_div] at he
  apply he.congr'
  filter_upwards [ht.eventually (eventually_ne_nhds hy)] with n hn
  have h₁ := (h.nonzero n α).1
  have h₂ := (h.nonzero n α).2
  simp only [Pi.div_apply]
  rw [eq_div_iff h₁,div_mul_eq_mul_div,div_eq_iff hn,ratio]
  field_simp

theorem required_growth (h : Cube.Calibration L G) (ha : Valid a)
    (ht : Tendsto (ratio G a α) atTop (𝓝 y)) (hy : y ≠ 0) :
    Tendsto (fun n => ‖Cube.colS G α n / Cube.colT G α n‖) atTop atTop := by
  have he := (relative_price h ha ht hy).norm
  rw [norm_zero] at he
  have hp : Tendsto (fun n => ‖Cube.colT G α n / Cube.colS G α n‖) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨he,Eventually.of_forall fun n =>
      norm_pos_iff.mpr (div_ne_zero (h.nonzero n α).2 (h.nonzero n α).1)⟩
  simpa only [Function.comp_def,← norm_inv,inv_div] using
    tendsto_inv_nhdsGT_zero.comp hp

end ChargeLimit.Mixing
