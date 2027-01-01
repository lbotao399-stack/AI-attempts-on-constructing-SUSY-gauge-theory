import LinkVolume.Escaping

/-! It suffices to treat dyadic orders increasing to infinity at vanishing density. Failure of the one-site estimate forces one path with arbitrarily large violations. -/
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

def MomentTest (tr : Trajectory) (i : ℕ) (F : ℕ → ℕ → ℂ) : Prop :=
  ∀ f : ℕ → ℕ, Intermediate tr i f → ∃ b : ℕ, ∀ᶠ N in atTop,
    let j := 2^(f N+1)
    (F N j).re ≤ (j.factorial:ℝ)*(scale tr N^b)^j

def original (tr : Trajectory) (i N j : ℕ) :=
  amplitude (tr.size i N) (tr.β i N) j

theorem middle_late (p : MomentTest tr i (original tr i)) : Late tr i := by
  by_contra h
  obtain ⟨x,e,t⟩ := escaping h
  obtain ⟨b,u⟩ := p x e
  apply not_eventually.mpr (t b)
  filter_upwards [u,raw_index e.2] with N a q
  intro _
  simpa only [q.2,original] using a

theorem diverging_iff (tr : Trajectory) (i : ℕ) :
    MomentTest tr i (original tr i) ↔ Dyadic tr i := by
  obtain ⟨_,u,_⟩ := equivalence tr i
  exact ⟨fun h => u.mpr (middle_late h).controls,fun h f e => thin_moment h f e.2⟩

#print axioms LinkVolume.MomentTest
#print axioms LinkVolume.original
#print axioms LinkVolume.middle_late
#print axioms LinkVolume.diverging_iff

end LinkVolume
end
