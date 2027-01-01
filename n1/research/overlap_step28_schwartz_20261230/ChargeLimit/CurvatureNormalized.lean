import ChargeLimit.CurvaturePointwise
import ChargeLimit.CurvatureYoung

/-! Massless one- and two-pair estimates after the full signed
normalization. A separate degree hypothesis is unnecessary. -/
noncomputable section
open Paper MeasureTheory Filter
namespace ChargeLimit.Curvature
open ScalarMass (term source matrix pairsCount Priced term_nonneg term_integrable)
open Neutral (reading)
open Contact (weighted)
open Finite (IndexWindow)
open Minor (fermionic)
variable {N : ℕ+} {β b : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {j : ℕ}
  {O : GaugeField (N*2) → Grassmann N}

theorem normalized (hc : IsCutoff κ) (hw : IndexWindow N κ) (hb : 0 ≤ b)
    (hp : ∀ U, wilsonWeight β κ U ≠ 0 → Priced 1 (O U) b) :
    ‖expectation β κ O‖ ≤ cost N β κ * b := by
  conv_rhs => lhs; rw [← optimum β hc hw]
  apply pay hc (finite _ N β hc)
  intro U
  exact (one_pair hc hw hb hp U).trans (mul_le_mul_of_nonneg_right
    (young (cost_pos _ _ _) (term_nonneg β hc 0 U) (response_nonneg β hc hw U)) hb)

lemma full_integrable (N : ℕ+) (β : ℝ) (hc : IsCutoff κ) :
    Integrable (full (N:=N) β κ) (gaugeMeasure (N*2)) :=
  (term_integrable N β hc 0).add ((term_integrable N β hc 2).sub
    ((term_integrable N β hc 0).const_mul _))

theorem full_mean (N : ℕ+) (β : ℝ) (hc : IsCutoff κ) :
    (∫ U, full β κ U ∂gaugeMeasure (N*2)) / fermionic N β κ =
      1 + (ScalarMass.mean N β κ 2 - Neutral.second (pairsCount N)) := by
  have h₀ := term_integrable N β hc 0
  have h₂ := term_integrable N β hc 2
  have hr := h₀.const_mul (Neutral.second (pairsCount N))
  have hs : Integrable (fun U => term β κ 2 U - Neutral.second (pairsCount N) *
      term β κ 0 U) (gaugeMeasure (N*2)) := h₂.sub hr
  unfold full
  rw [integral_add h₀ hs,integral_sub h₂ hr,integral_const_mul,
    add_div,sub_div,mul_div_assoc]
  change ScalarMass.mean N β κ 0 + (_ - _ * ScalarMass.mean N β κ 0) = _
  rw [ScalarMass.mean_zero N β hc,mul_one]
  rfl

theorem fourth (hc : IsCutoff κ) (hw : IndexWindow N κ) (hb : 0 ≤ b)
    (hp : ∀ U, wilsonWeight β κ U ≠ 0 → Priced 2 (O U) b) :
    ‖expectation β κ O‖ ≤ (1 + (ScalarMass.mean N β κ 2 -
      Neutral.second (pairsCount N))) * b := by
  rw [← full_mean N β hc]
  exact pay hc (full_integrable N β hc) (two_pairs hc hw hb hp)

end ChargeLimit.Curvature
