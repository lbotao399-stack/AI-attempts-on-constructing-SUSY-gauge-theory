import HeatScaling
import NormalizedWeight

/-! A uniform comparison after normalization for the scalar heat remainder.
The strictly local trace stays in both marked and unmarked base densities. -/
namespace Paper.Reflection
open MeasureTheory Filter Matrix YM.CF
open scoped Matrix.Norms.L2Operator Topology
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section

variable {N : ℕ+}

def heatRatio (cut : Lattice N) (U : GaugeField (N*2)) : ℝ :=
  let A := hermitianWilson cut (fermionLinks U)
  let u := 8 * Real.log (N.val:ℝ)
  let k := ⌈3072 * Real.log (N.val:ℝ)⌉₊
  Real.exp ((Matrix.trace (cfc (fun x : ℝ => Real.log (Real.cosh (u*x/2))) A)).re / 2 -
      (u / 4 * (Matrix.trace (localTraceMatrix A k)).re - 6 * (N.val:ℝ)^4 * Real.log 2))

/-- The measure may already be restricted to the support of the Wilson law.
The comparison uses the L¹ norm of the full marked density. It applies without
a pointwise ratio between the marked and vacuum Berezin coefficients. -/
theorem heat_ratio_comparison (cut : Lattice N) {μ : Measure (GaugeField (N*2))}
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
    {V : GaugeField (N*2) → ℝ} {F : GaugeField (N*2) → ℂ}
    (hn : ∀ᵐ U ∂μ, 0 ≤ V U) (hp : 0 < ∫ U, V U ∂μ)
    (hf : Integrable F μ) (hv : Integrable V μ)
    (hf' : Integrable (fun U => (heatRatio cut U : ℂ) * F U) μ)
    (hv' : Integrable (fun U => heatRatio cut U * V U) μ) :
    0 < (∫ U, heatRatio cut U * V U ∂μ) ∧
    ‖(∫ U, (heatRatio cut U : ℂ) * F U ∂μ) /
        ((∫ U, heatRatio cut U * V U ∂μ : ℝ) : ℂ) -
      (∫ U, F U ∂μ) / ((∫ U, V U ∂μ : ℝ) : ℂ)‖ ≤
      (Real.exp (393228 / (N.val:ℝ)) - 1) * ((∫ U, ‖F U‖ ∂μ) / ∫ U, V U ∂μ) := by
  let δ : ℝ := 196614 / (N.val:ℝ)
  have hr : ∀ᵐ U ∂μ, Real.exp (-δ) ≤ heatRatio cut U ∧ heatRatio cut U ≤ Real.exp δ := by
    filter_upwards [h] with U hu
    obtain ⟨a,b⟩ := abs_le.mp (logarithmic_heat_bound cut U hu)
    exact ⟨Real.exp_le_exp.mpr a,Real.exp_le_exp.mpr b⟩
  have e : Real.exp (393228 / (N.val:ℝ)) = Real.exp δ / Real.exp (-δ) := by
    rw [← Real.exp_sub]
    unfold δ
    congr 1
    ring
  rw [e]
  exact normalized_weight (Real.exp_pos _) hr hn hp hf hv hf' hv'

/-- For a uniformly bounded normalized absolute marked integral the preceding
bound vanishes, for any schedule with N tending to infinity. -/
theorem heat_ratio_limit (n : ℕ → ℕ+) (hn : Tendsto (fun j => (n j).val) atTop atTop)
    (C : ℝ) :
    Tendsto (fun j => (Real.exp (393228 / ((n j).val:ℝ)) - 1) * C) atTop (𝓝 0) := by
  have ht : Tendsto (fun j => ((n j).val:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have h := (tendsto_const_nhds (x := (393228:ℝ))).div_atTop ht
  simpa only [Function.comp_apply,Real.exp_zero,sub_self,zero_mul] using
    ((Real.continuous_exp.continuousAt.tendsto.comp h).sub_const 1).mul_const C

end
end Paper.Reflection
