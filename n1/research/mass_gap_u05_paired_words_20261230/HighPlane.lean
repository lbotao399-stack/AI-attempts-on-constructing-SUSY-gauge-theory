import PairedWords.UpWords
import PairedWords.Experiment

/-! Exact reflected insertions with the unshifted spin seam and the full Wilson matrix in the physical chart. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}

variable [NeZero n] (h : EvenBox n)
variable {J K : Type} [Fintype J] [Fintype K]

def highIntegral (b : Bool) (P : Observable n a J) (Q : Observable n a K)
    (β u m : ℝ) : ℂ :=
  let F := bitFermions (occupation (n := n))
  ∫ U, (gaugeDensity β U : ℂ) *
    prepared (downWord h F b P U * upWord h F b Q U) (wilsonH U) u m ∂linkMeasure n

theorem high_eq (b : Bool) (P : Observable n a J) (Q : Observable n a K)
    (β u m : ℝ) :
    highIntegral h b P Q β u m = majorana b P Q β u m := by
  let F := bitFermions (occupation (n := n))
  let τ := chart h a
  have hf : Filled (transported τ F) occupation := transport_filled τ F (bit_filled _)
  rw [majorana_eq,← physical_eq _ _ _ hf]
  unfold highIntegral physicalIntegral
  conv_rhs => rw [← τ.integral_cfg]
  apply integral_congr_ae
  filter_upwards with U
  rw [τ.density_cfg,heat_move,prepared_eq,up_eq,down_eq]
  rfl

theorem high_positive {b : Bool} {P : Observable n a J} (hp : Supported b P)
    {β u : ℝ} (hb : 0 ≤ β) (hu : 0 ≤ u) (m : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ highIntegral h b P P β u m = (t : ℂ) := by
  rw [high_eq]
  exact majorana_plane hp h hb hu m

variable {I : Type} [Fintype I] (E : Experiment n a I)

omit [Fintype I] in
theorem high_entry (i j : I) :
    letI := E.finite
    E.numerator i j = highIntegral h E.full (E.read i) (E.read j) E.β E.u E.m := by
  letI := E.finite
  exact (high_eq h _ _ _ _ _ _).symm

#print axioms PairedWords.highIntegral
#print axioms PairedWords.high_eq
#print axioms PairedWords.high_positive
#print axioms PairedWords.high_entry

end PairedWords
end
