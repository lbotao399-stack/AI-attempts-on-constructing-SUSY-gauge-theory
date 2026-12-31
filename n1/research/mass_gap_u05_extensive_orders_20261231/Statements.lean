import LinkVolume.Reflection

/-! The volume cost, extensive orders and equivalent sequence tests at a fixed period. Geometry is the original four-AP geometry. -/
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

def VolumeBound : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ (g : Geometry) (β : ℝ), 0 ≤ β → β ≤ (g.n:ℝ)^2 →
    gaugeMass g.n β ≤ (C*(g.n:ℝ)^18)^(g.n^4) * ‖denominator (n:=g.n) β 0‖) ∧
  ∀ (tr : Trajectory) (i m : ℕ),
    (∀ᶠ N in atTop, ∀ w : List (Slot (tr.size i N)), sites tr i N ≤ m*w.length →
      total (tr.β i N) w / ‖denominatorA tr i N‖ ≤ (scale tr N^(19*m))^w.length) ∧
    (∀ᶠ N in atTop, ∀ j ≤ pairCount (tr.size i N), sites tr i N ≤ m*j →
      ‖amplitude (tr.size i N) (tr.β i N) j‖ ≤ (j.factorial:ℝ)*(scale tr N^(19*m))^j)

theorem volume_bound : VolumeBound :=
  ⟨volume_cost,fun tr i m => ⟨extensive_words tr i m,extensive_moments tr i m⟩⟩

def OrderTests : Prop :=
  ∀ (tr : Trajectory) (i : ℕ),
    (WordTest tr i ↔ AllAbsolute tr i) ∧
    (MomentTest tr i (original tr i) ↔ Dyadic tr i) ∧
    (FiniteTest tr i ↔ Dyadic tr i) ∧
    (FiniteTest tr i ↔ Exclusion tr i) ∧ (FiniteTest tr i ↔ AllAbsolute tr i) ∧
    (FiniteTest tr i ↔ BareTest tr i) ∧ (FiniteTest tr i ↔ Uniform tr i)

theorem order_tests : OrderTests :=
  fun tr i => ⟨(word_iff tr i).symm,diverging_iff tr i,finite_iff tr i,single_period tr i⟩

#print axioms LinkVolume.VolumeBound
#print axioms LinkVolume.volume_bound
#print axioms LinkVolume.OrderTests
#print axioms LinkVolume.order_tests

end LinkVolume
end
