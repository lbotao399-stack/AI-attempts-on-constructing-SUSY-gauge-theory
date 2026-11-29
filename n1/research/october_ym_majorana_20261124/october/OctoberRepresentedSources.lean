-- SPDX-License-Identifier: Apache-2.0
import YM.RG.History

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson MeasureTheory

variable {n : Side} {G : Gauge} (R : Rep G n) {σ C Λ δ w : ℝ}

/-- The original represented exponent with any bounded measurable additive source. -/
theorem represented_exponent_with_source (h : R.Lawful σ C Λ δ w)
    {s : Config G n → ℝ} (hs : Envelope s) :
    Envelope (fun U => R.exponent U + s U) := by
  have paths := PathData.channels_env (n := n) h.paths R.p R.beta
  have activities : Envelope (R.activities.additive R.p) :=
    ⟨Activities.E_measurable h.labels.regular, (Activities.ESeries h.labels).bound⟩
  simpa only [Rep.exponent, sub_eq_add_neg] using
    ((((Envelope.const (V := Config G n) (R.v * Fintype.card (Site n))).add paths.neg).add
      activities.neg).add hs)

theorem recovered_exponentEnv (h : R.Lawful σ C Λ δ w) : Envelope R.exponent := by
  simpa only [add_zero] using represented_exponent_with_source R h (Envelope.const 0)

/-- Retain a bounded signed multiplier and an independent bounded real tilt. -/
theorem represented_mark_with_tilt (h : R.Lawful σ C Λ δ w)
    {F s : Config G n → ℝ} (hF : Envelope F) (hs : Envelope s) :
    Envelope (fun U => R.eval U * Real.exp (s U) * F U) := by
  have gas : Envelope (R.activities.gas R.p) :=
    ⟨Activities.gas_measurable h.labels.forced, (Activities.gasSeries h.labels).bound⟩
  have weight := (((represented_exponent_with_source R h hs).exp).mul gas).mul hF
  convert weight using 1
  funext U
  simp only [Rep.eval, Real.exp_add]
  ring

theorem recovered_envelope (h : R.Lawful σ C Λ δ w) : Envelope R.eval := by
  simpa only [Real.exp_zero, mul_one] using
    represented_mark_with_tilt R h (Envelope.const 1) (Envelope.const 0)

/-- A pointwise relative error valid even where the represented density or the mark vanishes. -/
theorem represented_tilt_error {F s : Config G n → ℝ} {ε : ℝ} (U : Config G n)
    (hs : |s U| ≤ ε) :
    |R.eval U * Real.exp (s U) * F U - R.eval U * F U| ≤
      (Real.exp ε - 1) * |R.eval U * F U| := by
  have hp := (abs_le.mp hs).2
  have hn := (abs_le.mp hs).1
  have lower := Real.add_one_le_exp (s U)
  have upper := Real.add_one_le_exp ε
  have he : |Real.exp (s U) - 1| ≤ Real.exp ε - 1 := by
    apply abs_le.mpr
    constructor
    · linarith
    · linarith [Real.exp_le_exp.mpr hp]
  rw [show R.eval U * Real.exp (s U) * F U - R.eval U * F U =
        (Real.exp (s U) - 1) * (R.eval U * F U) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right he (abs_nonneg _)

#print axioms represented_exponent_with_source
#print axioms recovered_exponentEnv
#print axioms represented_mark_with_tilt
#print axioms recovered_envelope
#print axioms represented_tilt_error
end OctoberRecovery
