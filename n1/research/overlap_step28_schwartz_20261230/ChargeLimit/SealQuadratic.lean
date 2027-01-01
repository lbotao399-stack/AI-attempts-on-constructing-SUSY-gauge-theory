import ChargeLimit.MarginLog
import ChargeLimit.VacuumTaylor

/-! Recover the exact directional Hessian from the value of a finite quadratic secant limit. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (hessian line)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x y : E} {b : ℝ}

lemma quotient_stationary {g : ℝ → ℝ}
    (h : Tendsto (fun t : ℝ => (g t - g 0) / t^2) (𝓝[≠] 0) (𝓝 b)) :
    HasDerivAt g 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have ht := h.mul (show Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  rw [zero_add,smul_eq_mul]
  field_simp

lemma from_quotient (hf : ContDiffAt ℝ 2 f (0:E))
    (h : Tendsto (fun t : ℝ => (f (t • x) - f 0) / t^2) (𝓝[≠] 0) (𝓝 b)) :
    fderiv ℝ f 0 x = 0 ∧ hessian f 0 x x / 2 = b := by
  have hd : ContDiffAt ℝ 2 (fun t => f (line 0 x t)) 0 :=
    ContDiffAt.comp 0 (g:=f) (by rwa [Chart.start]) (Chart.smooth_line 0 x).contDiffAt
  have ht : Tendsto (fun t : ℝ => (f (line 0 x t) - f (line 0 x 0)) / t^2)
      (𝓝[≠] 0) (𝓝 b) := by simpa only [line,zero_add,zero_smul] using h
  have hs := quotient_stationary (g:=fun t => f (line 0 x t)) ht
  have hh := Thermal.Vacuum.quadratic hd hs
  rw [Chart.along hf] at hh
  exact ⟨(along_first hf _).unique hs,tendsto_nhds_unique hh ht⟩

end ChargeLimit.BoxLaw
