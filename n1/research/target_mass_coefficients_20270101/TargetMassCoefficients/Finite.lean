import TargetMassCoefficients.Deletion

/-! At a finite cutoff the derivative norm always has a bound, independent of the starting coupling and the external slot. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped Real ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}
open DoubledMassNativeIntegrability
variable {c : SU2 → ℝ}
variable (e : Paper.Lattice N × Fin 4) (a : Fin 3)

theorem finite_row (b : GaugeField (N * 2) → Component N → ℂ)
    (hb : ∀ l, ContinuousOn (fun U => b U l) {U | Regular (fermionLinks U)}) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (U : GaugeField (N * 2)), Regular (fermionLinks U) →
      ∑ k, ‖follow e a b U k‖ ^ 2 ≤ B ^ 2 := by
  have h (k : Component N) : ContinuousOn (fun U => follow e a b U k)
      {U | Regular (fermionLinks U)} := by
    simpa only [strike, Matrix.of_apply, if_true] using strike_continuous e a k b hb k k
  choose f hf using fun k => (mask_measurable (h k)).2
  refine ⟨√(∑ k, f k ^ 2), Real.sqrt_nonneg _, fun U hu => ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  refine Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have j := hf k U
  rw [Set.indicator_of_mem (show U ∈ {V | Regular (fermionLinks V)} from hu)] at j
  exact j

theorem finite_deletion (b : GaugeField (N * 2) → Component N → ℂ)
    (hb : ∀ l, ContinuousOn (fun U => b U l) {U | Regular (fermionLinks U)}) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {c : SU2 → ℝ}, IsCutoff c → OnSupport N c →
      ∀ (β : ℝ) (i : Component N),
      Integrable (joint β c (strike e a i b)) (gaugeMeasure (N * 2)) ∧
      (∫ U, ‖joint β c (strike e a i b) U‖ ∂gaugeMeasure (N * 2)) ≤
        2 * B * √‖actualCenterSecond N β c‖ ∧
      ‖expectation β c (oneRemoved e a i b)‖ ≤ 2 * B * √‖actualCenterSecond N β c‖ := by
  obtain ⟨B, hB, g⟩ := finite_row e a b hb
  exact ⟨B, hB, fun {_} hc s β i => deletion e a β hc s i b hb hB fun U hw =>
    g U ((wilsonFamily N β hc).regular U hw)⟩

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.finite_row
#print axioms TargetMassCoefficients.finite_deletion
