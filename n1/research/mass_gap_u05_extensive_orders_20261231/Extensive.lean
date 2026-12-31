import LinkVolume.Envelopes

/-! Every extensive order is controlled. The exponent per insertion is independent of the cutoff and of the word once the volume fraction is fixed. -/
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

theorem extensive_power (a : 1 ≤ scale tr N) (h : sites tr i N ≤ m*j) :
    (scale tr N^19)^sites tr i N ≤ (scale tr N^(19*m))^j := by
  rw [pow_mul _ 19 m,← pow_mul _ m j]
  exact pow_le_pow_right₀ (one_le_pow₀ a) h

theorem extensive_words (tr : Trajectory) (i m : ℕ) :
    ∀ᶠ N in atTop, ∀ w : List (Slot (tr.size i N)), sites tr i N ≤ m*w.length →
      total (tr.β i N) w / ‖denominatorA tr i N‖ ≤
        (scale tr N^(19*m))^w.length := by
  filter_upwards [envelope_words tr i,scale_ge tr 1] with N e a
  exact fun w t => (e w).trans (extensive_power a t)

theorem extensive_moments (tr : Trajectory) (i m : ℕ) :
    ∀ᶠ N in atTop, ∀ j ≤ pairCount (tr.size i N), sites tr i N ≤ m*j →
      ‖amplitude (tr.size i N) (tr.β i N) j‖ ≤
        (j.factorial:ℝ) * (scale tr N^(19*m))^j := by
  filter_upwards [envelope_moments tr i,scale_ge tr 1] with N e a
  exact fun j b t => (e j b).trans
    (mul_le_mul_of_nonneg_left (extensive_power a t) (Nat.cast_nonneg _))

#print axioms LinkVolume.extensive_power
#print axioms LinkVolume.extensive_words
#print axioms LinkVolume.extensive_moments

end LinkVolume
end
