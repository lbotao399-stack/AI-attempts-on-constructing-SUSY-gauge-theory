import TargetMassCoefficients.Ratio

/-! Exact integrated square cost, retaining the mass response on the vacuum zero set. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped Real ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}
open DoubledMassNativeIntegrability
variable {c : SU2 → ℝ}

theorem gain_integrable (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c)
    {μ : Measure (GaugeField (N * 2))} (hm : μ ≤ gaugeMeasure (N * 2)) :
    Integrable (fun U => gain β c U ^ 2 * ‖price β c 0 U‖) μ := by
  have h := budget_integrable β hc hm 0
  have k := budget_integrable β hc hm 2
  have g : AEStronglyMeasurable (gain (N := N) β c) μ :=
    ((event β hc hm).1.aemeasurable.div h.aemeasurable).aestronglyMeasurable
  refine ((h.const_mul (12 * (Fintype.card (Paper.Lattice N) : ℝ))).add
    (k.const_mul 4)).mono' ((g.pow 2).mul h.aestronglyMeasurable) ?_
  filter_upwards [] with U
  rw [Real.norm_of_nonneg (by positivity)]
  exact gain_le β hc s U

theorem gain_exact (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c)
    {μ : Measure (GaugeField (N * 2))} (hm : μ ≤ gaugeMeasure (N * 2)) :
    (∫ U, gain (N := N) β c U ^ 2 * ‖price β c 0 U‖ ∂μ) +
      (∫ U, if price β c 0 U = 0 then 4 * ‖price β c 2 U‖ else 0 ∂μ) =
    12 * Fintype.card (Paper.Lattice N) * budget β c 0 μ + 4 * budget β c 2 μ := by
  have j := gain_integrable β hc s hm
  have h := (budget_integrable β hc hm 0).const_mul (12 * (Fintype.card (Paper.Lattice N) : ℝ))
  have k := (budget_integrable β hc hm 2).const_mul 4
  have w : Integrable (fun U => if price β c 0 U = 0 then 4 * ‖price β c 2 U‖ else 0) μ := by
    apply ((h.add k).sub j).congr
    filter_upwards [] with U
    exact sub_eq_iff_eq_add'.mpr (gain_balance β hc s U).symm
  rw [← integral_add j w]
  simp_rw [gain_balance β hc s]
  rw [integral_add h k, integral_const_mul, integral_const_mul]
  rfl

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.gain_integrable
#print axioms TargetMassCoefficients.gain_exact
