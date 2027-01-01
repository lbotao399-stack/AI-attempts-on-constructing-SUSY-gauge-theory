import ChargeLimit.ThermalHalf

/-! A comparison between integrals with original and half Gaussian decay. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

variable {f g : Mark N} {v w : Space N → ℝ}

lemma half_linear (hv : Continuous v) (hw : Continuous w) (β a b : ℝ) (c : SU2 → ℝ) :
    half β c (fun F => a * v F + b * w F) = a * half β c v + b * half β c w := by
  have hx := (Laplace.weighted_int (β/2) hv).const_mul a
  have hy := (Laplace.weighted_int (β/2) hw).const_mul b
  simp only [half,add_mul,mul_assoc,integral_add hx hy,integral_const_mul,add_div,mul_div_assoc]

lemma compare {u : Space N → ℝ} (hc : IsCutoff c) (hu : Continuous u)
    (hv : Continuous v) (hw : Continuous w) {d : ℝ}
    (h : ∀ F, u F * heat β F ≤ v F * heat β F + d * (w F * heat (β/2) F)) :
    mean β c u ≤ mean β c v + d * half β c w := by
  have hx := Laplace.weighted_int β hv
  have hy := (Laplace.weighted_int (β/2) hw).const_mul d
  have he := integral_mono (Laplace.weighted_int β hu) (hx.add hy) h
  simp only [Pi.add_apply] at he
  rw [integral_add hx hy,integral_const_mul] at he
  rw [mean,mean,half,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right he (Laplace.positive β hc N).le

end ChargeLimit.Thermal
