import ChargeLimit.MinorWords
import ChargeLimit.ContactDensity

/-! The one scalar loss in the normalized estimate is explicit.
It compares the pure Wilson partition function with the vacuum. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Minor
open Contact
variable {N : ℕ+}
open ChargeLimit.Finite Ordered MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}

theorem pf_bound (cut : Lattice N) (V : GaugeField N) (hv : Paper.Regular V)
    {m : ℝ} (hm : |m| ≤ 1) : ‖gluinoIntegral cut V m 0‖ ≤ 1 := by
  obtain ⟨ha,h⟩ := physical cut V hv hm
  have hb := vacuum_bound ha h
  rw [C,gluino_berezin cut V hv m,mul_div_cancel_right₀ _ mass_ne] at hb
  exact hb

theorem density_le (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2)) :
    density β c U ≤ wilsonWeight β c U := by
  by_cases h : wilsonWeight β c U = 0
  · simp [density,h]
  have hr := (wilsonFamily N β hc).regular U h
  exact mul_le_of_le_one_right ((wilsonFamily N β hc).nonneg U)
    ((Complex.re_le_norm _).trans (pf_bound _ _ hr (by norm_num)))

def bosonic (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) :=
  ∫ U, wilsonWeight β c U ∂gaugeMeasure (N*2)

def fermionic (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) :=
  ∫ U, density β c U ∂gaugeMeasure (N*2)

def loss (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) := bosonic N β c / fermionic N β c

lemma pure_integrable (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    Integrable (wilsonWeight β c) (gaugeMeasure (N*2)) :=
  (wilsonFamily N β hc).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem comparison (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    0 < fermionic N β c ∧ fermionic N β c ≤ bosonic N β c :=
  ⟨vacuum_pos N β hc,integral_mono (density_integrable _ _ hc)
    (pure_integrable _ _ hc) (density_le _ hc)⟩

theorem one_le_loss (N : ℕ+) (β : ℝ) (hc : IsCutoff c) : 1 ≤ loss N β c :=
  (one_le_div (comparison N β hc).1).mpr (comparison N β hc).2

end ChargeLimit.Minor
