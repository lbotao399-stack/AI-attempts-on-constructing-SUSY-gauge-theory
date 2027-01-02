import TargetThinOrders.Point

/-! Take the head of a field before integrating. The orientation factor cancels with the original vacuum. -/

namespace TargetThinOrders
noncomputable section
open Finset Filter Polynomial MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability
open TargetThinVolume (vacuum)
open TargetThinGluino TargetThinNull TargetThinAnnihilator TargetThinPressure
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {k : ℕ}
theorem density_head (β : ℝ) (hc : IsCutoff c) (P : List (Component N))
    (hp : P.length/2+1 ≤ Fintype.card (Component N)) (U : Links N) :
    ‖density β c (fun _ => word P) U‖ ≤
      budget (P.length/2) * (∑ j ∈ range (P.length/2+2), ‖price β c j U‖) *
        ‖vacuum N β c‖ := by
  let w := wilsonFamily N β hc
  let cut := opposite N
  let V := fermionLinks U
  let k := P.length/2
  change ‖(wilsonWeight β c U : ℂ) * probe (charge N * overlap cut V) P‖ ≤ _
  by_cases hw : wilsonWeight β c U = 0
  · rw [hw,Complex.ofReal_zero,zero_mul,norm_zero]
    have : 0 ≤ budget k := zero_le_one.trans (budget_ge _)
    exact mul_nonneg (mul_nonneg this (sum_nonneg fun _ _ => norm_nonneg _)) (norm_nonneg _)
  have r := w.regular U hw
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (native_head cut V r P) (norm_nonneg _)).trans_eq ?_
  have he : ‖(wilsonWeight β c U : ℂ)‖ * Head (row (point cut V)) k * ‖massIntegral N‖ =
      (∑ j ∈ range (k+2), ‖price β c j U‖) * ‖vacuum N β c‖ := by
    rw [Head,mul_sum,sum_mul,sum_mul]
    exact sum_congr rfl fun j hj =>
      normalize_jet β hc U r j ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hp)
  rw [mul_assoc (budget _ ) _ ‖vacuum N β c‖,← he]
  ring

theorem price_integral (β : ℝ) (hc : IsCutoff c)
    (hk : k+1 ≤ Fintype.card (Component N)) :
    (∫ U, (∑ j ∈ range (k+2), ‖price β c j U‖) ∂gaugeMeasure (N * 2)) =
      Head (row (nativePoly N β c true)) k := by
  rw [integral_finsetSum _ (fun i _ => budget_integrable β hc le_rfl i)]
  refine sum_congr rfl fun j hj => ?_
  rw [row,← absolute_coeff β hc j ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hk),
    Complex.ofReal_re]
  rfl

end
end TargetThinOrders

#print axioms TargetThinOrders.density_head
#print axioms TargetThinOrders.price_integral
