import HeatMeasurable
import PolynomialTilt

/-! The same squared-log schedule works for any polynomially bounded
absolute insertion, also when the measures vary with the lattice. -/
namespace Paper.Reflection
open MeasureTheory Filter
open scoped Topology
noncomputable section
variable {N : ℕ+}

def allOrdersRatio (cut : Lattice N) :=
  traceRatio cut (8 * Real.log (N.val:ℝ)^2) ⌈3072 * Real.log (N.val:ℝ)^2⌉₊

theorem marked_comparison (cut : Lattice N) {μ : Measure (GaugeField (N*2))}
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
    {V : GaugeField (N*2) → ℝ} {F : GaugeField (N*2) → ℂ}
    (hn : ∀ᵐ U ∂μ, 0 ≤ V U) (hp : 0 < ∫ U, V U ∂μ)
    (hf : Integrable F μ) (hv : Integrable V μ)
    (p : ℕ) (hs : ((p+7:ℕ):ℝ) ≤ Real.log (N.val:ℝ)) :
    0 < (∫ U, allOrdersRatio cut U * V U ∂μ) ∧
    ‖(∫ U, (allOrdersRatio cut U : ℂ) * F U ∂μ) /
        ((∫ U, allOrdersRatio cut U * V U ∂μ : ℝ) : ℂ) -
      (∫ U, F U ∂μ) / ((∫ U, V U ∂μ : ℝ) : ℂ)‖ ≤
      (Real.exp (393228 / (N.val:ℝ)^(p+1)) - 1) * ((∫ U, ‖F U‖ ∂μ) / ∫ U, V U ∂μ) := by
  let δ : ℝ := 196614 / (N.val:ℝ)^(p+1)
  have hr : ∀ᵐ U ∂μ, Real.exp (-δ) ≤ allOrdersRatio cut U ∧
      allOrdersRatio cut U ≤ Real.exp δ := by
    filter_upwards [h] with U hu
    obtain ⟨a,b⟩ := abs_le.mp (all_orders_heat_bound cut U hu p hs)
    exact ⟨Real.exp_le_exp.mpr a,Real.exp_le_exp.mpr b⟩
  have hm : AEStronglyMeasurable (allOrdersRatio cut) μ :=
    trace_ratio_measurable cut _ _ h
  have hb : ∀ᵐ U ∂μ, ‖allOrdersRatio cut U‖ ≤ Real.exp δ := by
    filter_upwards [hr] with U hu
    rw [Real.norm_of_nonneg ((Real.exp_pos _).le.trans hu.1)]
    exact hu.2
  have hf' := hf.bdd_mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hm)
    (c := Real.exp δ) (by simpa only [Function.comp_apply, Complex.norm_real] using hb)
  have e : Real.exp (393228 / (N.val:ℝ)^(p+1)) = Real.exp δ / Real.exp (-δ) := by
    rw [← Real.exp_sub]
    unfold δ
    congr 1
    ring
  rw [e]
  exact normalized_weight (Real.exp_pos _) hr hn hp hf hv hf' (hv.bdd_mul hm hb)

/-- No inverse fermion matrix or pointwise ratio of Berezin coefficients.
Only the normalized integral of the absolute marked density is charged. -/
theorem marked_limit (n : ℕ → ℕ+) (hn : Tendsto (fun j => (n j).val) atTop atTop)
    (cut : ∀ j, Lattice (n j)) (μ : ∀ j, Measure (GaugeField (n j * 2)))
    (V : ∀ j, GaugeField (n j * 2) → ℝ) (F : ∀ j, GaugeField (n j * 2) → ℂ)
    (h : ∀ᶠ j in atTop, ∀ᵐ U ∂μ j, Regular (fermionLinks U))
    (hv : ∀ᶠ j in atTop, (∀ᵐ U ∂μ j, 0 ≤ V j U) ∧ 0 < (∫ U, V j U ∂μ j) ∧
      Integrable (F j) (μ j) ∧ Integrable (V j) (μ j))
    (p : ℕ) (C : ℝ)
    (hb : ∀ᶠ j in atTop, (∫ U, ‖F j U‖ ∂μ j) / (∫ U, V j U ∂μ j) ≤ C * ((n j).val:ℝ)^p) :
    Tendsto (fun j =>
      (∫ U, (allOrdersRatio (cut j) U : ℂ) * F j U ∂μ j) /
        ((∫ U, allOrdersRatio (cut j) U * V j U ∂μ j : ℝ) : ℂ) -
      (∫ U, F j U ∂μ j) / ((∫ U, V j U ∂μ j : ℝ) : ℂ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun j => ((n j).val:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hs := (Real.tendsto_log_atTop.comp ht).eventually
    (eventually_ge_atTop ((p+7:ℕ):ℝ))
  refine squeeze_zero_norm' ?_ (polynomial_tilt_limit n hn p C)
  filter_upwards [h,hv,hb,hs] with j hj v b s
  refine (marked_comparison (cut j) hj v.1 v.2.1 v.2.2.1 v.2.2.2 p s).2.trans ?_
  exact mul_le_mul_of_nonneg_left b (sub_nonneg.mpr (Real.one_le_exp (by positivity)))

end
end Paper.Reflection
