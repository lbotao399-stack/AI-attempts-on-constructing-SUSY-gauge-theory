import TargetThinOrders.Density

/-! The field-dependent balancing radius never appears in the integral. -/

namespace TargetThinOrders
noncomputable section
open Finset Filter Polynomial MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability
open TargetThinVolume (vacuum)
open TargetThinGluino TargetThinNull TargetThinAnnihilator TargetThinPressure
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {k : ℕ}
def cost (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (k : ℕ) : ℝ :=
  budget k * Head (row (nativePoly N β c true)) k

theorem variation_head (β : ℝ) (hc : IsCutoff c) (P : List (Component N))
    (hp : P.length/2+1 ≤ Fintype.card (Component N)) :
    variation β c (fun _ => word P) ≤ cost N β c (P.length/2) * ‖vacuum N β c‖ := by
  rw [TargetThinGluino.variation,cost,← price_integral β hc hp,← integral_const_mul,← integral_mul_const]
  refine integral_mono (density_integrable hc β (tame_const (word P))).norm ?_
    (density_head β hc P hp)
  exact ((integrable_finsetSum _ (fun i _ => budget_integrable β hc le_rfl i)).const_mul
    (budget (P.length/2))).mul_const _

theorem native_nn (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (k : ℕ) :
    0 ≤ row (nativePoly N β c true) k :=
  (Complex.nonneg_iff.mp (polynomial_nonneg N β hc k)).1

theorem cost_nn (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (k : ℕ) : 0 ≤ cost N β c k :=
  mul_nonneg (zero_le_one.trans (budget_ge _)) (sum_nonneg fun j _ => native_nn N β hc j)

theorem cost_mono (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    Monotone (cost N β c) := by
  intro i j hij
  refine mul_le_mul ?_ ?_ ?_ (zero_le_one.trans (budget_ge j))
  · exact add_le_add_left (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hij)) _
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun k _ _ => native_nn N β hc k
  · exact sum_nonneg fun k _ => native_nn N β hc k

end
end TargetThinOrders

#print axioms TargetThinOrders.cost
#print axioms TargetThinOrders.variation_head
#print axioms TargetThinOrders.native_nn
#print axioms TargetThinOrders.cost_nn
#print axioms TargetThinOrders.cost_mono
