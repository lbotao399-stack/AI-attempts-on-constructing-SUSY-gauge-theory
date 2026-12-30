import SeaHopping.Inverse

/-! Resolve the projected first slot at each true height, then integrate the three terms against one law. No endpoint has been resampled. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
open SeaEndpoint
variable {x y : Site s.reference.geometry.n} (p : Walk x y) (i l : Fin 4) (a b : Fin 3)

theorem transport_control : Controlled s (transport p i a) 1 :=
  ⟨(transport_cont _ _ _).measurable,fun U _ => (transport_unit p i a U).le⟩

include hs in
theorem raw_charge (w : Family s) (U : Field s) (c : ℝ) :
    chargeAt s (readRow s (y,i,b)) (pairedFamily s w) U c =
      ∑ k : Fin 3, (entry p k b U : ℂ) *
        chargeAt s (transport p i k) (pairedFamily s w) U c := by
  simp only [charge_formula hs,pairedFamily,readRow,piece,← as_line]
  rw [inverse_pair p i b _ U,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

include hs in
theorem raw_observed (w : Family s) (φ : Test) (U : Field s) :
    observed s (readRow s (y,i,b)) (pairedFamily s w) (φ ∘ jointReport p) U =
      ∑ k : Fin 3, observed s (transport p i k) (pairedFamily s w)
        (SeaEndpoint.weight k b φ ∘ jointReport p) U := by
  simp only [observed,SeaSpectator.packet,raw_charge hs p i b,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [Function.comp_apply,SeaEndpoint.weight,jointReport,channel,entry,← mul_assoc]
  rw [mul_comm (φ _)]

include hs in
theorem raw_value {w : Family s} {B : ℝ} (hw : Controlled s w B)
    {φ : Test} (hφ : Measurable φ) (bφ : ∀ z, ‖φ z‖ ≤ 1) :
    value s (readRow s (y,i,b)) (pairedFamily s w) (φ ∘ jointReport p) =
      ∑ k : Fin 3, value s (transport p i k) (pairedFamily s w)
        (SeaEndpoint.weight k b φ ∘ jointReport p) := by
  unfold value
  simp_rw [raw_observed hs p i b]
  rw [integral_finset_sum,Finset.sum_div]
  intro k _
  exact observed_integrable hs (transport_control p i k) (paired_control hw)
    ((weight_meas k b hφ).comp (joint_meas p)) (M:=1)
    (fun _ _ _ _ => weight_bound k b bφ _)

#print axioms XuGap.SeaHopping.transport_control
#print axioms XuGap.SeaHopping.raw_charge
#print axioms XuGap.SeaHopping.raw_observed
#print axioms XuGap.SeaHopping.raw_value

end XuGap.SeaHopping
