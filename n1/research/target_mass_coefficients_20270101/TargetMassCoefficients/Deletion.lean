import TargetMassCoefficients.Strike

/-! One differentiated overlap row times one spectator. The coefficient estimate and the mass cost use the same bare law. -/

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

/-- Ordered product with its intrinsic onsite subtraction. -/
def oneRemoved (i : Component N) (b : GaugeField (N * 2) → Component N → ℂ)
    (U : GaugeField (N * 2)) : Grassmann N :=
  ∑ l, ∑ k, (b U l * overlapSlope (opposite N) (fermionLinks U) e a l k) • wick i k

theorem deletion (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c)
    (i : Component N) (b : GaugeField (N * 2) → Component N → ℂ)
    (hb : ∀ l, ContinuousOn (fun U => b U l) {U | Regular (fermionLinks U)})
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ U, wilsonWeight β c U ≠ 0 → ∑ k, ‖follow e a b U k‖ ^ 2 ≤ B ^ 2) :
    Integrable (joint β c (strike e a i b)) (gaugeMeasure (N * 2)) ∧
    (∫ U, ‖joint β c (strike e a i b) U‖ ∂gaugeMeasure (N * 2)) ≤
      2 * B * √‖actualCenterSecond N β c‖ ∧
    ‖expectation β c (oneRemoved e a i b)‖ ≤ 2 * B * √‖actualCenterSecond N β c‖ := by
  have d := fixed β hc s (strike e a i b) (strike_continuous e a i b hb) hB
    (by intro U w; rw [strike_cost]; exact h U w)
  have eq : (fun U => mark (strike e a i b U)) = oneRemoved e a i b :=
    funext (strike_word e a i b)
  rw [eq] at d
  exact d

theorem row_budget (b : GaugeField (N * 2) → Component N → ℂ) (U : GaugeField (N * 2))
    {B : ℝ} (h : ∑ l, ‖b U l‖ * (∑ k,
      ‖overlapSlope (opposite N) (fermionLinks U) e a l k‖) ≤ B) :
    ∑ k, ‖follow e a b U k‖ ^ 2 ≤ B ^ 2 := by
  have u : ∑ k, ‖follow e a b U k‖ ≤ B := by
    refine le_trans (Finset.sum_le_sum fun k _ => norm_sum_le _ _) ?_
    rw [Finset.sum_comm]
    simpa only [norm_mul, Finset.mul_sum] using h
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) u 2)
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)) (norm_nonneg _)

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.oneRemoved
#print axioms TargetMassCoefficients.deletion
#print axioms TargetMassCoefficients.row_budget
