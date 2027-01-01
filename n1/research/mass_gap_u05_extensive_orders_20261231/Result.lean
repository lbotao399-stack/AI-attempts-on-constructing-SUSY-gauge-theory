import LinkVolume.Statements

/-! Joint finite-volume estimates, exact criterion and conditional transfer. A disk with a volume-dependent exponent does not settle the fixed-power test. -/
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
open LatticeDag.OneMap LatticeDag.Exchange XuGap.OriginalMeasure
variable {D : Notes tr}

def Approximation : Prop :=
  ∀ (tr : Trajectory) (i : ℕ),
    (∀ᶠ N in atTop, Free (sea (tr.size i N) (tr.β i N)) (tr.a N^(19*sites tr i N+2))) ∧
    (∀ᶠ N in atTop, ∀ l d, terms tr i N l ≤ d →
      ∀ w : List (Slot (tr.size i N)),
        ‖readPerturbed (tr.β i N) (finiteOverlap d) (fun _ => mon w) -
          expect (tr.β i N) 0 (fun _ => mon w)‖ ≤ tr.a N^l) ∧
    (∀ᶠ N in atTop, ∀ l d, depthAll tr i N l ≤ d →
      SeaDisk.partition (n:=tr.size i N) (tr.β i N) (finiteOverlap d) ≠ 0 ∧
      ∀ j ≤ pairCount (tr.size i N),
        ‖finiteMoment (tr.size i N) (tr.β i N) d j - original tr i N j‖ ≤ tr.a N^l)

theorem approximation : Approximation :=
  fun tr i => ⟨tiny_disk tr i,all_lengths tr i,finite_moments tr i⟩

def OrderedTransfer : Prop :=
  ∀ {tr : Trajectory} (D : Notes tr), Covariant D.R →
    (∀ μ V, D.θ μ V = LatticeDag.Symmetry.lrefl (μ-1) V) →
    Conventions D → FiniteReduction D → ReflectionPositiveO (exactNotes D)

theorem ordered_transfer : OrderedTransfer :=
  fun _ => reflection_of_finite

def Claim : Prop := VolumeBound ∧ OrderTests ∧ Approximation ∧ OrderedTransfer

theorem verified : LinkVolume.Claim :=
  ⟨volume_bound,order_tests,approximation,ordered_transfer⟩

#print axioms LinkVolume.Approximation
#print axioms LinkVolume.approximation
#print axioms LinkVolume.OrderedTransfer
#print axioms LinkVolume.ordered_transfer
#print axioms LinkVolume.Claim
#print axioms LinkVolume.verified

end LinkVolume
end
