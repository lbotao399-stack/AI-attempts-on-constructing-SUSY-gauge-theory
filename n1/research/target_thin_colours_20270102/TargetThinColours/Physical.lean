import TargetThinColours.Radius

/-! The original centered evaluation is the real, opposite-seam, same-field partition ratio. -/

namespace TargetThinColours
noncomputable section
open Finset Filter MeasureTheory TargetMassCoefficients
open Paper hiding word factors
open YM.CF YM.Lattice YM.CF.Lat TargetWardResponse
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
open TargetThinCollisions TargetThinSinglets TargetLocalPairMass TargetDistinctPairContacts TargetOccupationCoefficients
open Classical
variable {j : ℕ}
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
open TargetThinPressure

theorem actual_massive (U : GaugeField (N*2)) (t : ℝ) :
    centeredD (actualD U) t = massive (opposite N) (fermionLinks U) t := by
  change centeredD (overlap (opposite N) (fermionLinks U)) t = _
  ext i k
  simp only [centeredD,massive,Matrix.add_apply,Matrix.smul_apply,
    Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one,smul_eq_mul]

theorem numerator (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (t : ℝ) :
    (∫ U : GaugeField (N*2), (wilsonWeight β c U : ℂ) *
       berezin (gaussian (onSpin chargeConj * centeredD (actualD U) t))
       ∂gaugeMeasure (N*2)) =
      (partition (wilsonFamily N β hc) (opposite N) t : ℂ) * massIntegral N := by
  rw [partition,← integral_complex_ofReal,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with U
  rw [sea_cast,actual_massive]
  let w := wilsonFamily N β hc
  change (w.density U : ℂ) * _ = _ * _
  by_cases hw : w.density U = 0
  · simp [hw,show (wilsonFamily N β hc).density U = 0 from hw]
  rw [gluino_berezin _ _ (w.regular U hw),← mul_assoc]

theorem opposite_ratio (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (t : ℝ) :
    actualCenterPartition N β c t = (ratio N β hc t : ℂ) := by
  have h : vacuumZ N β c = (partition (wilsonFamily N β hc) (opposite N) 0 : ℂ) *
      massIntegral N := by
    rw [vacuumZ,partition_function β hc,partition_cast]
  have live := nativeVacuum_ne N β c hc
  rw [h] at live
  have hm := right_ne_zero_of_mul live
  rw [actualCenterPartition,numerator N β hc,h,ratio,Complex.ofReal_div,
    mul_div_mul_right _ _ hm]

end
end TargetThinColours

#print axioms TargetThinColours.actual_massive
#print axioms TargetThinColours.numerator
#print axioms TargetThinColours.opposite_ratio
