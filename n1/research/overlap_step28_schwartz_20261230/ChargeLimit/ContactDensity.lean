import ChargeLimit.ContactSmooth

/-! A nonnegative density for the vacuum marginal only. The common
Berezin orientation is kept outside the integral. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Complex Filter MeasureTheory
open scoped Topology ComplexOrder

variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}

def density (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) : ℝ :=
  wilsonWeight β c U * (gluinoIntegral (opposite N) (fermionLinks U) 0 0).re

lemma density_nonneg (hc : IsCutoff c) (U : GaugeField (N*2)) : 0 ≤ density β c U := by
  by_cases h : wilsonWeight β c U = 0
  · simp [density,h]
  have hr := (wilsonFamily N β hc).regular U h
  exact mul_nonneg ((wilsonFamily N β hc).nonneg U)
    (Complex.le_def.mp (gluino_nonneg _ _ hr)).1

lemma density_at (hc : IsCutoff c) (h : wilsonWeight β c U ≠ 0) :
    ContinuousAt (density (N:=N) β c) U := by
  have t : ∀ᶠ V : GaugeField (N*2) in 𝓝 U, Regular (fermionLinks V) :=
    (((wilsonFamily N β hc).continuous.continuousAt (x:=U)).eventually_ne h).mono
      fun V hV => (wilsonFamily N β hc).regular V hV
  exact (wilsonFamily N β hc).continuous.continuousAt.mul
    (Complex.continuous_re.continuousAt.comp
      (((integral_continuous (opposite N) 0 0).comp links_continuous.continuousOn
        fun _ hV => hV).continuousAt t))

lemma density_free (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    0 < density β c (trivialField (N*2)) := by
  rw [density,links_trivial]
  exact mul_pos (wilsonFamily N β hc).free (Complex.lt_def.mp (gluino_free _)).1

theorem weighted_one (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2)) :
    weighted β c (fun _ => 1) U = (density β c U : ℂ) * massIntegral N := by
  by_cases h : wilsonWeight β c U = 0
  · simp [weighted,density,h]
  have hr := (wilsonFamily N β hc).regular U h
  have hg := gluino_berezin (opposite N) (fermionLinks U) hr 0
  rw [massless] at hg
  have he := Complex.conj_eq_iff_re.mp (gluino_real (opposite N) (fermionLinks U) hr 0)
  simp only [weighted,density,C,mul_one,hg,ofReal_mul,he,mul_assoc]

theorem density_integrable (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    Integrable (density (N:=N) β c) (gaugeMeasure (N*2)) := by
  have h := ((smooth_integrable β hc
    (smooth_const (N:=N*2) (1 : Grassmann N))).div_const (massIntegral N)).re
  refine h.congr (Eventually.of_forall fun V => ?_)
  change (weighted _ _ _ _ / _).re = _
  rw [weighted_one β hc,mul_div_cancel_right₀ _ mass_ne,ofReal_re]

theorem vacuum_eq (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    latticeIntegral (N:=N) β c (fun _ => 1) =
      (↑(∫ U, density β c U ∂gaugeMeasure (N*2)) : ℂ) * massIntegral N := by
  rw [← integral_complex_ofReal,← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall (weighted_one β hc))

theorem vacuum_pos (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    0 < ∫ U, density β c U ∂gaugeMeasure (N*2) := by
  have h := ((Paper.step03 (N:=N)).2.2.1 β c hc).2.1
  rw [vacuum_eq _ _ hc,mul_div_cancel_right₀ _ mass_ne] at h
  exact (Complex.lt_def.mp h).1

end ChargeLimit.Contact
