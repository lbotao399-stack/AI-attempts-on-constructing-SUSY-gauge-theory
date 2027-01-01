import LinkVolume.SeriesTail
import LinkVolume.SeaDist

/-! Finite Wilson polynomial with exactly d binomial terms. The approximation is measured only where the original gauge density is nonzero. -/
noncomputable section
namespace LinkVolume
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GaugeMass XuGap.ActualU2APShiftPower
open XuGap.ActualU2FlatKinetic XuGap.ActualU2FlatInvertibility
open XuGap.ActualU2GWAlgebra XuGap.ActualU2PfaffianBinomial
variable {n : ℕ} [NeZero n] {U V : Config n} {A B T : Op n}
variable {k : ℕ} {μ : Fin 4} {β δ r t : ℝ}
open SeaDisk
open XuGap.ActualU1SignScalarU01
open scoped Classical
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1AdjointChordU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1MatrixSpectralU01
open MeasureTheory XuGap.ActualU1GaugeContinuityU01
variable {c ε : ℝ} {u v : SU2} {P Q : Mat2}
open BoundaryWords ThermalWords TwistedVacuum PairedWords
open LatticeGap XuGap.ActualU1SourceWellDefinedU01
variable {ρ : ℝ} {g : Geometry}
open LatticeDag.BoundsSplit LatticeDag.Ordered
variable {tr : Trajectory} {i N j l m d b : ℕ}
variable {f : ℕ → ℕ}
open XuGap.OriginalMeasure
variable {z : ℂ} {S : Config n → Op n}
open LatticeDag.Compact LatticeDag.Exchange
variable {P : Config n → Obs n} {B₀ : ℝ}

def finiteSign (H : Op n) (d : ℕ) := ((1/16:ℂ) • H) * cutSeries (slack H) d

def finiteOverlap (d : ℕ) (U : Config n) :=
  (1/2:ℂ) • (1 + chir * finiteSign (wilsonH U) d)

theorem sign_bound (h : gaugeDensity β U ≠ 0) (d : ℕ) :
    ‖finiteSign (wilsonH U) d - polarity (wilsonH U)‖ ≤
      512 * (1023/1024:ℝ)^d := by
  let H := wilsonH U
  change ‖((1/16:ℂ) • H) * cutSeries (slack H) d -
    ((1/16:ℂ) • H) * binMatrix (slack H)‖ ≤ _
  rw [norm_sub_rev,← mul_sub]
  apply (norm_mul_le _ _).trans
  rw [norm_smul]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (wilson_size h) (norm_nonneg _))
    (cut_bound (actual_slack_admitted β U h) (by norm_num) d) (norm_nonneg _)
      (by positivity)).trans_eq
  norm_num
  ring

theorem finite_bound (h : gaugeDensity β U ≠ 0) (d : ℕ) :
    ‖finiteOverlap d U - overlap U‖ ≤ 256 * (1023/1024:ℝ)^d := by
  rw [finiteOverlap,overlap,← smul_sub,add_sub_add_left_eq_sub,← mul_sub,norm_smul]
  apply (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)).trans
  rw [chir_size,one_mul]
  exact (mul_le_mul_of_nonneg_left (sign_bound h d) (norm_nonneg _)).trans_eq
    (by norm_num; ring)

#print axioms LinkVolume.finiteSign
#print axioms LinkVolume.finiteOverlap
#print axioms LinkVolume.sign_bound
#print axioms LinkVolume.finite_bound

end LinkVolume
end
