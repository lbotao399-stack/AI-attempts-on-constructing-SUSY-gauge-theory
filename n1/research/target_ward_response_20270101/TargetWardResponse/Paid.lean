import TargetWardResponse.OneMass

/-! An absolute derivative bound under IsCutoff alone, including singular Dirac matrices. -/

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

variable (e : Paper.Lattice N × Fin 4) (a : Fin 3) (i : Component N)
variable (y : Paper.Lattice N) (ρ σ t : Fin 4)
theorem follow_row (β : ℝ) (hc : IsCutoff c) (m : ℕ) (d : far m y e)
    (U : GaugeField (N*2)) (hw : wilsonWeight β c U ≠ 0) :
    ∑ k, ‖follow e a (letter y ρ σ t) U k‖^2 ≤ (amplitude * rate^m * √3)^2 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  exact (row_error (opposite N) _ e a m ((wilsonFamily N β hc).regular U hw) _
    (actual_support e y ρ σ t m d U)).trans
    (mul_le_mul_of_nonneg_left (letter_cost y ρ σ t U) (sq_nonneg _))

theorem all_pointwise (β : ℝ) (hc : IsCutoff c) (m : ℕ) (d : far m y e)
    (U : GaugeField (N*2)) :
    ‖signedValue e a i y ρ σ t β c U‖ ≤ amplitude * rate^m * √3 * allowance β c U := by
  have ha := amp_pos
  have hr := rate_pos
  by_cases hw : wilsonWeight β c U = 0
  · simp only [signedValue, nativeDensity, hw, Complex.ofReal_zero, zero_mul, zero_div, norm_zero]
    unfold allowance major
    positivity
  rw [payment e a i y ρ σ t β hc]
  exact row_all β hc U i _ (by positivity) (follow_row e a y ρ σ t β hc m d U hw)

theorem all_absolute (β : ℝ) (hc : IsCutoff c) (m : ℕ) (d : far m y e) :
    (∫ U, ‖signedValue e a i y ρ σ t β c U‖ ∂gaugeMeasure (N*2)) ≤
      amplitude * rate^m * √3 * rowPrice N β c := by
  have g := first_price (N := N) β hc
  have k := integral_mono (single_integrable y ρ σ t e a i β hc).norm
    (g.1.const_mul (amplitude * rate^m * √3)) (all_pointwise e a i y ρ σ t β hc m d)
  rw [integral_const_mul] at k
  have ha := amp_pos
  have hr := rate_pos
  exact k.trans (mul_le_mul_of_nonneg_left g.2 (by positivity))

end
end TargetWardResponse

#print axioms TargetWardResponse.follow_row
#print axioms TargetWardResponse.all_pointwise
#print axioms TargetWardResponse.all_absolute
