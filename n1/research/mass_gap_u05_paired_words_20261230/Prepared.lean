import PairedWords.Majorana
import TwistedVacuum.Plane

/-! Read directly against the oriented empty product and the onsite spin-J pair source. -/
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
variable {J K : Type} [Fintype J] [Fintype K]

def prepared (T : Carrier (Slot n)) (H : Op n) (u m : ℝ) : ℂ :=
  let F := bitFermions (occupation (n := n))
  F.vacuum ((T * (exponential (m • comparisonMass n) * exponential (u • quantize F H))) *
    (exponential (pairSource n) * emptyProduct n))

theorem prepared_eq (T : Carrier (Slot n)) (H : Op n) (u m : ℝ) :
    prepared T H u m =
      (bitFermions occupation).vacuum (T * heat (bitFermions occupation) H u m) := by
  rw [prepared,comparisonMass_eq,source_eq,oriented_initial,heat,mul_assoc T]

variable [NeZero n]

def majorana (b : Bool) (P : Observable n a J) (Q : Observable n a K) (β u m : ℝ) : ℂ :=
  let F := bitFermions (occupation (n := n))
  ∫ U, (gaugeDensity β U : ℂ) *
    prepared (reversed F b P U * ordered F b Q U) (wilsonH U) u m ∂linkMeasure n

theorem majorana_eq (b : Bool) (P : Observable n a J) (Q : Observable n a K)
    (β u m : ℝ) :
    majorana b P Q β u m = pairedIntegral (embed b P) (embed b Q) β u m := by
  rw [← physical_eq _ _ _ (bit_filled occupation)]
  simp only [majorana,prepared_eq,physicalIntegral]

theorem majorana_plane {b : Bool} {O : Observable n a J} (h : Supported b O)
    (hn : EvenBox n) {β u : ℝ} (hb : 0 ≤ β) (hu : 0 ≤ u) (m : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ majorana b O O β u m = (t : ℂ) := by
  rw [majorana_eq]
  exact nonnegative (admits h) hn hb hu m

#print axioms PairedWords.prepared
#print axioms PairedWords.prepared_eq
#print axioms PairedWords.majorana
#print axioms PairedWords.majorana_eq
#print axioms PairedWords.majorana_plane

end PairedWords
end
