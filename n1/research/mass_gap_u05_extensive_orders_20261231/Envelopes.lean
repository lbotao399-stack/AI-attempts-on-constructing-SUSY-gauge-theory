import LinkVolume.UnitSource
import LinkVolume.TrajectoryCost

/-! Uniform in the entire word, including repeated letters. All admissible ordinary moment orders are covered by the same finite envelope. -/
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

theorem total_cap (h : Even n) (β : ℝ) (w : List (Slot n)) :
    total β w ≤ gaugeMass n β := by
  have e := total_upper h β zero_lt_one le_rfl w
  simpa only [unit_sea h,Real.sqrt_one,inv_one,one_pow,mul_one] using e

theorem envelope_words (tr : Trajectory) (i : ℕ) :
    ∀ᶠ N in atTop, ∀ w : List (Slot (tr.size i N)),
      total (tr.β i N) w / ‖denominatorA tr i N‖ ≤ (scale tr N^19)^sites tr i N := by
  filter_upwards [expense_only tr i] with N d
  intro w
  exact (div_le_div_of_nonneg_right (total_cap (tr.lattice i N).even _ w)
    (norm_nonneg _)).trans d

theorem envelope_moments (tr : Trajectory) (i : ℕ) :
    ∀ᶠ N in atTop, ∀ j ≤ pairCount (tr.size i N),
      ‖amplitude (tr.size i N) (tr.β i N) j‖ ≤
        (j.factorial:ℝ) * (scale tr N^19)^sites tr i N := by
  filter_upwards [expense_bound tr i] with N d
  intro j a
  exact (moment_cap (tr.lattice i N).even _ a).trans
    (mul_le_mul_of_nonneg_left d (Nat.cast_nonneg _))

#print axioms LinkVolume.total_cap
#print axioms LinkVolume.envelope_words
#print axioms LinkVolume.envelope_moments

end LinkVolume
end
