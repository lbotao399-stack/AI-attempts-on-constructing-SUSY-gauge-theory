import TargetThinOrders.Bound
import TargetThinPressure.Whole
import TargetMassCoefficients.Events

/-! Remove the balancing radius on each actual field, keeping the original orientation. -/

namespace TargetThinOrders
noncomputable section
open Finset Filter Polynomial MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability
open TargetThinVolume (vacuum)
open TargetThinGluino TargetThinNull TargetThinAnnihilator TargetThinPressure
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {k : ℕ}
theorem native_head (cut : Paper.Lattice N) (V : GaugeField N) (h : Regular V)
    (P : List (Component N)) :
    ‖probe (charge N * overlap cut V) P‖ ≤
      budget (P.length/2) * Head (row (point cut V)) (P.length/2) * ‖massIntegral N‖ := by
  have m := norm_pos_iff.mpr (mass_ne (N := N))
  apply (div_le_iff₀ m).mp
  refine degree_free _ (TargetMassCoefficients.point_coeff cut V h) (point_shape cut V h) ?_
  intro t ht hu
  have e : probe (charge N * massive cut V t) [] =
      gluinoIntegral cut V t 0 * massIntegral N := by
    rw [probe,word,List.map_nil,List.prod_nil,mul_one]
    exact gluino_berezin cut V h t
  rw [point_real cut V h,div_mul_eq_mul_div]
  apply (div_le_iff₀ m).mpr
  have p := native_word cut V h ht hu P
  rwa [e,norm_mul] at p

theorem normalize_jet (β : ℝ) (hc : IsCutoff c) (U : Links N)
    (r : Regular (fermionLinks U)) (j : ℕ) (hj : j ≤ Fintype.card (Component N)) :
    ‖(wilsonWeight β c U : ℂ)‖ * row (point (opposite N) (fermionLinks U)) j *
      ‖massIntegral N‖ = ‖price β c j U‖ * ‖vacuum N β c‖ := by
  rw [coeval _ (TargetMassCoefficients.point_coeff _ _ r),
    point,coeff_mul_C,centeredPoint,DoubledMassNativeJets.point_coeff _ _ j hj]
  change _ = ‖jetDensity β c true j U / vacuumZ N β c‖ * ‖vacuumZ N β c‖
  rw [norm_div,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (nativeVacuum_ne N β c hc)),
    mul_assoc,← norm_mul,inv_mul_cancel_right₀ (mass_ne (N := N))]
  rw [← norm_mul,jetDensity,mul_div_assoc]
  rfl

end
end TargetThinOrders

#print axioms TargetThinOrders.native_head
#print axioms TargetThinOrders.normalize_jet
