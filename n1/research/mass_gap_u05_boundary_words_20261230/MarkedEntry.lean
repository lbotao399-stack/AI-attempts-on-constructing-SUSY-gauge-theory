import BoundaryWords.RealIntegral
import PairedWords.HighPlane

/-! The gauge mark passes through the half-period change of variables. Keep the order of the two inserted products. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a μ : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
variable {J K : Type} [Fintype J] [Fintype K] {m : ℝ} {w : Config n → ℝ}

theorem weighted_entry (hn : EvenBox n) (h : SymmetricMark a w) (b : Bool)
    (P : Observable n a J) (Q : Observable n a K) (β u m : ℝ) :
    let F := bitFermions (occupation (n:=n))
    markedPair w (embed b P) (embed b Q) β u m =
      ∫ U : Config n, (w U:ℂ) * ((gaugeDensity β U:ℂ) *
        prepared (downWord hn F b P U * upWord hn F b Q U) (wilsonH U) u m) ∂linkMeasure n := by
  let F := bitFermions (occupation (n:=n))
  let τ := chart hn a
  have hf : Filled (transported τ F) occupation := transport_filled τ F (bit_filled _)
  dsimp only
  unfold markedPair
  conv_lhs => rw [← τ.integral_cfg]
  apply integral_congr_ae
  filter_upwards with U
  rw [h.move_eq,integrand,original_density,τ.density_cfg,matrixValue,
    change_basis _ _ _ (transported τ F) (bit_filled _) hf,pairedValue,mixed_A,
    rear_reversed _ hf,front_ordered,heat_move,prepared_eq,up_eq,down_eq]
  rfl

#print axioms BoundaryWords.weighted_entry

end BoundaryWords
end
