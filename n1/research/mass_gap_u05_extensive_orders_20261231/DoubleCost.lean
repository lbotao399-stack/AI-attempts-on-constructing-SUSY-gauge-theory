import LinkVolume.Perturbed

/-! Changing both the observable integral and its normalization costs at most a quadratic factor in the partition ratio. -/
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

theorem double_cost (he : Even n) (q : P ∈ LatticeDag.Compact.Good n)
    (k : 0 ≤ B₀) (b : ∀ U, weighted 1 (P U) ≤ B₀)
    (v : Near β S r) (t : Probeable β S) (j : SummableLinks β (SeaDisk.inserted S P))
    (a : denominator (n:=n) β 0 ≠ 0)
    (h : ‖SeaDisk.partition β S - denominator (n:=n) β 0‖ ≤
      1/2*‖denominator (n:=n) β 0‖) :
    let R := gaugeMass n β / ‖denominator (n:=n) β 0‖
    ‖readPerturbed β S P - expect β 0 P‖ ≤
      (2*R * B₀ * (1 + 2*R)) * loss (drift n 1 r) := by
  intro R
  have e := partition_cost he zero_lt_one le_rfl v t
  rw [unit_sea he] at e
  have c := segment_expect he q zero_lt_one le_rfl le_rfl zero_le_one β a b
  rw [unit_sea he] at c
  have f : 2*R = gaugeMass n β / (‖denominator (n:=n) β 0‖/2) := by
    dsimp [R]
    ring
  rw [f]
  apply ratio_estimate (half_pos (norm_pos_iff.mpr a)) (floor_of_small h)
    a (raw_difference he q b v j) e
  exact c.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (mass_nonneg _ _)
    (half_pos (norm_pos_iff.mpr a)) (half_le_self (norm_nonneg _))) k)

theorem quadratic_charge (h : 1 ≤ r) (k : 0 ≤ t) (p : 0 ≤ δ) :
    2*r*t*(1+2*r) * δ ≤ (6*r*(r*δ))*t := by
  have e : 0 ≤ r := by linarith
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith : 1+2*r ≤ 3*r)
      (show 0 ≤ 2*r*t by positivity)) p).trans_eq
  ring

#print axioms LinkVolume.double_cost
#print axioms LinkVolume.quadratic_charge

end LinkVolume
end
