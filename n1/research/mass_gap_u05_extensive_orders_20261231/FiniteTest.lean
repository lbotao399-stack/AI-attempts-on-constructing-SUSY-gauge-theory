import LinkVolume.UnitError
import LinkVolume.FiniteMoments

/-! A fixed finite polynomial at each cutoff suffices in the remaining sparse test. All moments at one cutoff use the same kernel and normalization. -/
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

def cutTable (tr : Trajectory) (i N j : ℕ) :=
  finiteMoment (tr.size i N) (tr.β i N) (depthAll tr i N 0) j

def FiniteTest (tr : Trajectory) (i : ℕ) := MomentTest tr i (cutTable tr i)

theorem compare_table (tr : Trajectory) (i : ℕ) :
    ∀ᶠ N in atTop, ∀ j ≤ pairCount (tr.size i N),
      ‖cutTable tr i N j - original tr i N j‖ ≤ 1 := by
  filter_upwards [finite_moments tr i] with N h
  intro j b
  simpa only [cutTable,original,pow_zero] using (h 0 _ le_rfl).2 j b

theorem finite_iff (tr : Trajectory) (i : ℕ) : FiniteTest tr i ↔ Dyadic tr i :=
  (unit_error (compare_table tr i)).trans (diverging_iff tr i)

theorem single_period (tr : Trajectory) (i : ℕ) :
    (FiniteTest tr i ↔ Exclusion tr i) ∧ (FiniteTest tr i ↔ AllAbsolute tr i) ∧
    (FiniteTest tr i ↔ BareTest tr i) ∧ (FiniteTest tr i ↔ Uniform tr i) := by
  obtain ⟨e,_,w,b,_,r⟩ := equivalence tr i
  have h := finite_iff tr i
  exact ⟨h.trans e,h.trans w,h.trans b,h.trans r⟩

#print axioms LinkVolume.cutTable
#print axioms LinkVolume.FiniteTest
#print axioms LinkVolume.compare_table
#print axioms LinkVolume.finite_iff
#print axioms LinkVolume.single_period

end LinkVolume
end
