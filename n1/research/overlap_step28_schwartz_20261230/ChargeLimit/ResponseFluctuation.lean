import ChargeLimit.ResponseRatio

/-! The exact fluctuation term in the quadratic coefficient is beta times a true Gibbs second moment. The first-order average vanishes. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Expansion
variable (D : Expansion N c)

lemma centered (hc : IsCutoff c) (β : ℝ) : Laplace.average β c D.l = 0 := by
  rw [Laplace.average_eq hc,D.cancel_a]

lemma square (β : ℝ) (F : Space N) :
    D.correction β 0 F = (β^2/2) * (prefactor c 1 F * D.l F ^ 2) := by
  rw [correction,D.initial,slope,increment,D.zero,mul_zero,ratioExp_zero]
  ring

theorem fluctuation (hc : IsCutoff c) (β : ℝ) :
    D.coefficient β 0 = D.error β 0 + (β/2) * Laplace.average β c (fun F => D.l F ^ 2) := by
  rw [coefficient,funext (D.square β),Laplace.scale_mean,Laplace.average_eq hc]
  field_simp

theorem fluctuation_zero (hc : IsCutoff c) :
    Tendsto (fun β : ℝ => β * Laplace.average β c (fun F => D.l F ^ 2)) atTop (𝓝 0) := by
  have h : Continuous (fun F => D.l F ^ 2) := D.linear.pow 2
  simpa only [pow_one] using Laplace.gibbs_remainder hc h D.stationary

theorem coefficient_limit (hc : IsCutoff c) :
    Tendsto (fun β => D.coefficient β 0) atTop (𝓝 0) := by
  have he : Tendsto (fun β : ℝ => (β,(0:ℝ))) atTop both :=
    tendsto_id.prodMk tendsto_const_nhds
  have ht := ((D.error_zero hc).comp he).add ((D.fluctuation_zero hc).div_const 2)
  rw [zero_div,zero_add] at ht
  apply ht.congr'
  refine Eventually.of_forall fun β => ?_
  simp only [Function.comp_apply,D.fluctuation hc,div_mul_eq_mul_div]

end Expansion

end ChargeLimit.Thermal
