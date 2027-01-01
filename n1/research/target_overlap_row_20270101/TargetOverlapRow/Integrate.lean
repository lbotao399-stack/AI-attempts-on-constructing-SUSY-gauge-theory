import TargetOverlapRow.Joint

/-! Absolute integration on the same support. The raw Gram bound includes singular fermion matrices. -/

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
variable (e : Paper.Lattice N × Fin 4) (a : Fin 3) (i : Component N)
variable (y : Paper.Lattice N) (ρ σ t : Fin 4)

theorem signed_measured (β : ℝ) (hc : IsCutoff c) :
    AEStronglyMeasurable (signedValue e a i y ρ σ t β c) (gaugeMeasure (N*2)) := by
  let b := letter y ρ σ t
  let R := {U : GaugeField (N*2) | Regular (fermionLinks U)}
  have u : signedValue e a i y ρ σ t β c = fun U =>
      ∑ k, R.indicator (fun Z => follow e a b Z k) U * raw β c U i k := by
    funext U
    rw [payment e a i y ρ σ t β hc]
    by_cases hw : wilsonWeight β c U = 0
    · simp [TargetMassCoefficients.raw_apply, nativeDensity, hw]
    have hr : U ∈ R := (wilsonFamily N β hc).regular U hw
    simp only [Set.indicator_of_mem hr, b]
  rw [u]
  refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => AEStronglyMeasurable.mul ?_ ?_
  · have v := strike_continuous e a i b
      (fun l => (continuous_letter y ρ σ t l).continuousOn) i k
    simp only [strike, Matrix.of_apply] at v
    exact (mask_measurable v).1.aestronglyMeasurable
  simp_rw [TargetMassCoefficients.raw_apply]
  exact ((nativeDensity_integrable N β c hc _).div_const _).aestronglyMeasurable

theorem signed_major (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c)
    (m : ℕ) (d : far m y e) (U : GaugeField (N*2)) :
    ‖signedValue e a i y ρ σ t β c U‖ ≤ amplitude * rate^m * √3 * major β c U := by
  have h := amp_pos
  have r := rate_pos
  by_cases hw : wilsonWeight β c U = 0
  · simp only [signedValue, nativeDensity, hw, Complex.ofReal_zero, zero_mul, zero_div, norm_zero]
    unfold major
    positivity
  rw [payment e a i y ρ σ t β hc]
  exact row_pair β hc s U i _ (by positivity)
    (from_support e a β s m (letter y ρ σ t) (fun Z _ => actual_support e y ρ σ t m d Z)
      (fun Z _ => by
        rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
        exact letter_cost y ρ σ t Z) U hw)

end
end TargetOverlapRow

#print axioms TargetOverlapRow.signed_measured
#print axioms TargetOverlapRow.signed_major
