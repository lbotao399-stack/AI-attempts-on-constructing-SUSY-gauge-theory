import LinkVolume.TinyDisk
import BoundaryWords.RatioEstimate
import BoundaryWords.FreeExpansion

/-! Normalized observables under an arbitrary integrable perturbation, with each of the two denominators kept in the comparison. -/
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

def readPerturbed (β : ℝ) (S : Config n → Op n) (P : Config n → Obs n) :=
  linkRead β (SeaDisk.inserted S P) / SeaDisk.partition β S

theorem raw_difference (he : Even n) (q : P ∈ LatticeDag.Compact.Good n) (b : ∀ U, weighted 1 (P U) ≤ B₀)
    (v : Near β S r) (j : SummableLinks β (SeaDisk.inserted S P)) :
    ‖linkRead β (SeaDisk.inserted S P) - linkRead β (sharpValue P 0)‖ ≤
      gaugeMass n β * B₀ * loss (drift n 1 r) := by
  have h := seaCost_sup he q zero_lt_one le_rfl b β
  rw [unit_sea he] at h
  have p : 0 ≤ r := (norm_nonneg _).trans (v (identityConfig n)
    (identity_gauge_positive β).ne')
  apply (perturb_cost he q zero_lt_one le_rfl v j).trans
  exact mul_le_mul_of_nonneg_right h (mul_nonneg (Real.exp_nonneg _)
    (drift_nn _ zero_lt_one p))

theorem floor_of_small {x y : ℂ} (h : ‖x-y‖ ≤ 1/2*‖y‖) : ‖y‖/2 ≤ ‖x‖ := by
  rw [norm_sub_rev] at h
  linarith [norm_sub_norm_le y x]

#print axioms LinkVolume.readPerturbed
#print axioms LinkVolume.raw_difference
#print axioms LinkVolume.floor_of_small

end LinkVolume
end
