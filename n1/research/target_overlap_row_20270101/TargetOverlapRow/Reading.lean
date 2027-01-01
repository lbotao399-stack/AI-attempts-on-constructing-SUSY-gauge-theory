import TargetOverlapRow.Row
import TargetMassCoefficients.Array

/-! Application to the two remaining microscopic letters, without a prior bound on a differentiated row. -/

namespace TargetOverlapRow
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
variable (e : Paper.Lattice N × Fin 4) (a : Fin 3)

theorem from_support (β : ℝ) (s : OnSupport N c) (m : ℕ)
    (b : GaugeField (N * 2) → Component N → ℂ)
    (d : ∀ U, wilsonWeight β c U ≠ 0 → ∀ l : Component N, b U l ≠ 0 → far m l.1 e)
    {B : ℝ} (h : ∀ U, wilsonWeight β c U ≠ 0 → ∑ l, ‖b U l‖ ^ 2 ≤ B ^ 2)
    (U : GaugeField (N * 2)) (hw : wilsonWeight β c U ≠ 0) :
    ∑ k, ‖follow e a b U k‖ ^ 2 ≤ (amplitude * rate^m * B)^2 := by
  rw [mul_pow]
  exact (row_error (opposite N) _ e a m (s β U hw).1 (b U) (d U hw)).trans
    (mul_le_mul_of_nonneg_left (h U hw) (sq_nonneg _))

theorem distant (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c)
    (i : Component N) (m : ℕ)
    (b : GaugeField (N * 2) → Component N → ℂ)
    (hb : ∀ l, ContinuousOn (fun U => b U l) {U | Regular (fermionLinks U)})
    (d : ∀ U, wilsonWeight β c U ≠ 0 → ∀ l : Component N, b U l ≠ 0 → far m l.1 e)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ U, wilsonWeight β c U ≠ 0 → ∑ l, ‖b U l‖ ^ 2 ≤ B ^ 2) :
    Integrable (joint β c (strike e a i b)) (gaugeMeasure (N * 2)) ∧
    (∫ U, ‖joint β c (strike e a i b) U‖ ∂gaugeMeasure (N * 2)) ≤
      2 * (amplitude * rate^m * B) * √‖actualCenterSecond N β c‖ ∧
    ‖expectation β c (oneRemoved e a i b)‖ ≤
      2 * (amplitude * rate^m * B) * √‖actualCenterSecond N β c‖ :=
  deletion e a β hc s i b hb
    (mul_nonneg (mul_nonneg amp_pos.le (pow_nonneg rate_pos.le _)) hB)
    (from_support e a β s m b d h)

end
end TargetOverlapRow

#print axioms TargetOverlapRow.from_support
#print axioms TargetOverlapRow.distant
