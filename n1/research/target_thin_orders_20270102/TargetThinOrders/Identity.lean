import TargetThinOrders.Complete
import TargetOccupationCoefficients.TotalVariation

/-! An exact sum of physical centered variations, before any limiting or fitting operation. -/

namespace TargetThinOrders
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability
open TargetThinVolume (vacuum)
open TargetLocalPairMass TargetOccupationCoefficients
open TargetThinGluino TargetThinNull TargetThinAnnihilator TargetThinPressure
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {k : ℕ}
theorem one_line (β : ℝ) (hc : IsCutoff c) {l : List (Slot N)} (h : l.Nodup) :
    centeredPrice β c (slots l) =
      (∫ U, ‖atom β c l U‖ ∂gaugeMeasure (N*2)) * ‖vacuum N β c‖ := by
  rw [centeredPrice,← phased,mixed,mass,← integral_mul_const]
  apply integral_congr_ae
  refine Eventually.of_forall fun U => ?_
  dsimp only
  rw [packed β c U h,atom,norm_div]
  change _ = _ / ‖vacuumZ N β c‖ * ‖vacuumZ N β c‖
  rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (nativeVacuum_ne N β c hc))]
  simp only [word,List.map_nil,List.prod_nil,one_mul]
  rfl

theorem occupation (β : ℝ) (hc : IsCutoff c) (N : ℕ+) (j : ℕ) :
    ∑ l ∈ stratum N j, centeredPrice β c (slots l) =
      ‖(nativePoly N β c true).coeff j‖ * ‖vacuum N β c‖ := by
  rw [← variation_exact β hc N j]
  unfold TargetOccupationCoefficients.variation
  rw [integral_finsetSum _ (fun a _ => (atom_integrable β hc a).norm),sum_mul]
  exact sum_congr rfl fun l hl => one_line β hc (membership hl).1

end
end TargetThinOrders

#print axioms TargetThinOrders.one_line
#print axioms TargetThinOrders.occupation
