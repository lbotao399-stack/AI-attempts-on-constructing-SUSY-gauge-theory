import ChargeLimit.CurvatureMean

/-! A linear majorant for the geometric mean. Optimizing after gauge
integration costs the square root of one plus the literal susceptibility. -/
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

def cost (N : ℕ+) (β : ℝ) (κ : SU2 → ℝ) := Real.sqrt (1+‖reading N β κ‖)

lemma cost_pos (N : ℕ+) (β : ℝ) (κ : SU2 → ℝ) : 0 < cost N β κ := by
  unfold cost
  positivity

lemma cost_sq (N : ℕ+) (β : ℝ) (κ : SU2 → ℝ) :
    (cost N β κ)^2 = 1+‖reading N β κ‖ := Real.sq_sqrt (by positivity)

def line (s β : ℝ) (κ : SU2 → ℝ) (U : GaugeField (N*2)) :=
  ((s^2+1) * term β κ 0 U + response β κ U) / (2*s)

lemma young {s d g : ℝ} (hs : 0 < s) (hd : 0 ≤ d) (hg : 0 ≤ g) :
    Real.sqrt (d * (d+g)) ≤ ((s^2+1)*d+g) / (2*s) := by
  rw [Real.sqrt_mul hd,le_div_iff₀ (by positivity)]
  have he := sq_nonneg (s*Real.sqrt d - Real.sqrt (d+g))
  rw [sub_sq,mul_pow,Real.sq_sqrt hd,Real.sq_sqrt (add_nonneg hd hg)] at he
  linarith only [he]

lemma finite (s : ℝ) (N : ℕ+) (β : ℝ) (hc : IsCutoff κ) :
    Integrable (line (N:=N) s β κ) (gaugeMeasure (N*2)) :=
  (((term_integrable N β hc 0).const_mul _).add (integrable N β hc)).div_const _

theorem optimum (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ) :
    (∫ U, line (cost N β κ) β κ U ∂gaugeMeasure (N*2)) / fermionic N β κ =
      cost N β κ := by
  unfold line
  rw [integral_div,integral_add ((term_integrable N β hc 0).const_mul _) (integrable N β hc),
    integral_const_mul,div_right_comm,add_div,mul_div_assoc,measure β hc hw]
  change ((_+1) * ScalarMass.mean N β κ 0 + _) / _ = _
  rw [ScalarMass.mean_zero N β hc,mul_one,div_eq_iff (by
    have := cost_pos N β κ
    positivity)]
  linarith only [cost_sq N β κ]

end ChargeLimit.Curvature
