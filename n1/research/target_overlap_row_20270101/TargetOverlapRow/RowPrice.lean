import TargetOverlapRow.Half

/-! The original raw row has a square-root envelope with the single vacuum coefficient. -/

namespace TargetOverlapRow
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix

def major (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) : ℝ :=
  √(‖price β c 0 U‖ * (‖price β c 0 U‖ + 2 * ‖price β c 2 U‖))

theorem cost (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    Integrable (major (N := N) β c) (gaugeMeasure (N*2)) ∧
    (∫ U, major β c U ∂gaugeMeasure (N*2)) ≤ √(1 + 2 * ‖actualCenterSecond N β c‖) := by
  have a := budget_integrable β hc (μ := gaugeMeasure (N*2)) le_rfl 0
  have b := budget_integrable β hc (μ := gaugeMeasure (N*2)) le_rfl 2
  have f := aggregate a (a.add (b.const_mul 2))
    (show Integrable (fun _ => (0:ℝ)) (gaugeMeasure (N*2)) from integrable_zero _ _ _)
    (fun _ => norm_nonneg _) (fun U => add_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))) (fun _ => le_rfl)
  simp only [Pi.add_apply, zero_pow (by decide : 2 ≠ 0),
    mul_zero, add_zero, integral_zero] at f
  refine ⟨f.1, f.2.trans ?_⟩
  rw [integral_add a (b.const_mul 2), integral_const_mul]
  change √(budget β c 0 (gaugeMeasure (N*2)) * (budget β c 0 (gaugeMeasure (N*2)) +
    2 * budget β c 2 (gaugeMeasure (N*2)))) ≤ _
  rw [budget_eq β hc 0 (by decide), budget_eq β hc 2 le_rfl, zero_coeff N β hc, norm_one,
    one_mul, center_second_coeff]

theorem row_pair (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c)
    (U : GaugeField (N*2)) (i : Component N) (v : Component N → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∑ k, ‖v k‖^2 ≤ B^2) :
    ‖∑ k, v k * raw β c U i k‖ ≤ B * major β c U := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖v k‖)
    (fun k => ‖raw β c U i k‖)
  have u := h.trans (mul_le_mul hb (each β hc s U i) (by positivity) (sq_nonneg _))
  have g := Real.sqrt_le_sqrt u
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB] at g

end
end TargetOverlapRow

#print axioms TargetOverlapRow.major
#print axioms TargetOverlapRow.cost
#print axioms TargetOverlapRow.row_pair
