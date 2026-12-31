import ChargeLimit.PressureGap
import ChargeLimit.MinorPartition

/-! The pure-to-fermionic mass ratio grows at least exponentially
in the number of sites, independently of the bare coupling. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Pressure
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open ChargeLimit.Minor Contact MeasureTheory
variable {c : SU2 → ℝ}

lemma density_gap (hN : 3 ≤ N.val) (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2)) :
    density β c U ≤ wilsonWeight β c U * Real.exp (-rate N) := by
  by_cases h : wilsonWeight β c U = 0
  · simp [density,h]
  have hr := (wilsonFamily N β hc).regular U h
  exact mul_le_mul_of_nonneg_left
    ((Complex.re_le_norm _).trans (vacuum_decay _ _ hr hN)) ((wilsonFamily N β hc).nonneg U)

theorem fermionic_gap (hN : 3 ≤ N.val) (β : ℝ) (hc : IsCutoff c) :
    fermionic N β c ≤ bosonic N β c * Real.exp (-rate N) := by
  rw [bosonic,← integral_mul_const]
  exact integral_mono (density_integrable N β hc) ((pure_integrable N β hc).mul_const _)
    (density_gap hN β hc)

theorem loss_lower (hN : 3 ≤ N.val) (β : ℝ) (hc : IsCutoff c) :
    Real.exp (rate N) ≤ loss N β c := by
  have he := fermionic_gap hN β hc
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm] at he
  exact (le_div_iff₀ (comparison N β hc).1).mpr he

def residual (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) :=
  Real.exp (-rate N) * loss N β c

theorem residual_ge (hN : 3 ≤ N.val) (β : ℝ) (hc : IsCutoff c) :
    1 ≤ residual N β c := by
  rw [residual,Real.exp_neg,← div_eq_inv_mul,one_le_div (Real.exp_pos _)]
  exact loss_lower hN β hc

end ChargeLimit.Pressure
