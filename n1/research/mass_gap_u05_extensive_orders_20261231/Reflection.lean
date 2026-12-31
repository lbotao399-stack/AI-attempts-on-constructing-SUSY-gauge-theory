import LinkVolume.FiniteTest
import SeaDisk.Result

/-! The specific remaining intermediate-order test in the ordered reflection reduction. The second, signed condition is unchanged. -/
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
open LatticeDag.OneMap
variable {D : Notes tr}

def FiniteReduction (D : Notes tr) : Prop :=
  ∀ᶠ i in atTop, FiniteTest tr i ∧
    ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ (k : ℕ) (W : Fin k → Word),
      (∀ j, Strict tr i μ δ D.G (W j)) → Deficit (exactNotes D) i μ W

theorem same_inputs (D : Notes tr) : FiniteReduction D ↔ SparseReduction D := by
  simp only [FiniteReduction,SparseReduction,finite_iff]

theorem reflection_of_finite (p : Covariant D.R)
    (q : ∀ μ V, D.θ μ V = LatticeDag.Symmetry.lrefl (μ-1) V)
    (v : Conventions D) (h : FiniteReduction D) : ReflectionPositiveO (exactNotes D) := by
  have s : SeaDisk.SparseTransfer := SeaDisk.verified.2.2.2
  exact s D p q v ((same_inputs D).mp h)

#print axioms LinkVolume.FiniteReduction
#print axioms LinkVolume.same_inputs
#print axioms LinkVolume.reflection_of_finite

end LinkVolume
end
