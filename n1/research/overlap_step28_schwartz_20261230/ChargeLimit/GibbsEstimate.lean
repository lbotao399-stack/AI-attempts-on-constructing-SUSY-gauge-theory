import ChargeLimit.GibbsTilt

/-! Normalize the peak and product of Haar masses with an error exponential only in the number of free links. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Gibbs

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

variable {a A b C K t : ℝ} {hc : IsCutoff c}

def base (β r : ℝ) (hc : IsCutoff c) (V : GaugeField N) :=
  peak β hc V * mass r ^ m N

structure Estimate (β t K r : ℝ) (hc : IsCutoff c) (V : GaugeField N) (G : Links (Free N)) : Prop where
  maximal : weight β c V G = peak β hc V
  pos : 0 < peak β hc V
  lower : base β r hc V * Real.exp (-K * (m N:ℝ)) ≤ TreeHaar.density β c V
  upper : tilt β c V G (t*β) ≤ base β r hc V * Real.exp (K * (m N:ℝ))

lemma gaussian_pos (s : ℝ) : 0 ≤ gaussian s :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem Pinned.estimate (h : Pinned β hc V a A b G) (hA : 0 ≤ A) (hb : 0 < β)
    (hr : 0 < r) (hR : r ≤ b) (hs : β*r^2 = 1)
    (hh : gaussian (a/2*β) ≤ C * mass r) (hp : 1 ≤ C) :
    Estimate β (a/2) (A + Real.log C) r hc V G := by
  have h0 := h.pos
  have hc0 := one_pos.trans_le hp
  have h1 := mass_pos hr
  have hn : (0:ℝ) ≤ m N := Nat.cast_nonneg _
  have hl := mul_nonneg (Real.log_nonneg hp) hn
  have hl' := mul_nonneg hA hn
  refine ⟨h.maximal,h.pos,?_,?_⟩
  · apply le_trans _ (h.lower hA hb hr hR hs)
    rw [base,mul_right_comm (peak _ _ _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) h0.le) (pow_nonneg h1.le _)
  apply h.tilt.trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gaussian_pos _) hh (m N)) h0.le).trans
  rw [base,mul_pow,mul_comm (C^m N),← mul_assoc,← Real.exp_log (pow_pos hc0 (m N)),Real.log_pow]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
    (mul_nonneg h0.le (pow_nonneg h1.le _))

end ChargeLimit.Gibbs
