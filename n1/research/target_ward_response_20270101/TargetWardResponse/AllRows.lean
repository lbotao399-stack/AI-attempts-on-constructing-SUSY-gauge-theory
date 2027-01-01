import TargetWardResponse.Reading

/-! No topological assumption. Keep the first mass coefficient on the rank-deficient locus. -/

namespace TargetWardResponse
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
open TargetOverlapRow
open TargetForceContacts

def allowance (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) : ℝ :=
  major β c U + ‖price β c 1 U‖

theorem each_all (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2)) (i : Component N) :
    ∑ j, ‖raw β c U i j‖ ^ 2 ≤ allowance β c U ^ 2 := by
  have h := half_mass _ (center_skew β c U) i
  rw [centered_square β hc U] at h
  have k : major β c U ^ 2 = ‖price β c 0 U‖ * (‖price β c 0 U‖ + 2 * ‖price β c 2 U‖) :=
    Real.sq_sqrt (by positivity)
  rw [contact_size β hc, allowance]
  have e : 0 ≤ major β c U := Real.sqrt_nonneg _
  nlinarith [mul_nonneg e (norm_nonneg (price β c 1 U))]

theorem row_all (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2))
    (i : Component N) (v : Component N → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∑ k, ‖v k‖^2 ≤ B^2) :
    ‖∑ k, v k * raw β c U i k‖ ≤ B * allowance β c U := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖v k‖)
    (fun k => ‖raw β c U i k‖)
  have g := Real.sqrt_le_sqrt (h.trans (mul_le_mul hb (each_all β hc U i)
    (by positivity) (sq_nonneg _)))
  have u : 0 ≤ allowance β c U := add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB, Real.sqrt_sq u] at g

theorem first_price (β : ℝ) (hc : IsCutoff c) :
    Integrable (allowance (N := N) β c) (gaugeMeasure (N*2)) ∧
    (∫ U, allowance β c U ∂gaugeMeasure (N*2)) ≤
      √(1 + 2 * ‖actualCenterSecond N β c‖) + ‖(nativePoly N β c true).coeff 1‖ := by
  have h := TargetOverlapRow.cost N β hc
  have k := budget_integrable β hc (μ := gaugeMeasure (N*2)) le_rfl 1
  refine ⟨h.1.add k, ?_⟩
  unfold allowance
  rw [integral_add h.1 k]
  exact add_le_add h.2 (budget_eq β hc 1 (by decide)).le

end
end TargetWardResponse

#print axioms TargetWardResponse.allowance
#print axioms TargetWardResponse.each_all
#print axioms TargetWardResponse.row_all
#print axioms TargetWardResponse.first_price
