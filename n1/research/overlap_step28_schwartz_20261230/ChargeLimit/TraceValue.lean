import ChargeLimit.TraceSmooth

/-! A finite two-sided quadratic secant determines the first and second derivatives. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LogDet

open scoped ContDiff
open Chart (line hessian diag)
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X × Y → ℝ} {x : X} {y : Y}

variable {b : ℝ} {g : ℝ → ℝ}

lemma vanishing (h : Tendsto (ThermalJet.quotient g) (𝓝[≠] 0) (𝓝 b)) :
    HasDerivAt g 0 0 := by
  have ht := h.mul ThermalJet.punctured
  rw [mul_zero] at ht
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t hn
  have hm : t ≠ 0 := hn
  simp only [ThermalJet.quotient,zero_add,smul_eq_mul]
  field_simp

lemma value (hg : ContDiffAt ℝ 2 g 0)
    (h : Tendsto (ThermalJet.quotient g) (𝓝[≠] 0) (𝓝 b)) :
    b = iteratedDeriv 2 g 0 / 2 :=
  tendsto_nhds_unique h (Thermal.Vacuum.quadratic hg (vanishing h))

lemma two {g f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    iteratedDeriv 2 (fun t => f t / 2 - g t) 0 =
    iteratedDeriv 2 f 0 / 2 - iteratedDeriv 2 g 0 := by
  change iteratedDeriv 2 ((fun t => f t / 2) - g) 0 = _
  rw [iteratedDeriv_sub (hf.div_const 2) hg,iteratedDeriv_div_const]

end ChargeLimit.LogDet
