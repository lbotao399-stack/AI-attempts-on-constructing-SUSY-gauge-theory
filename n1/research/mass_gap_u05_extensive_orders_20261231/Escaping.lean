import LinkVolume.LatePowers
import LinkVolume.Middle

/-! Any failure of the late tests has a witness with increasing cutoff indices and with orders that diverge but occupy a vanishing fraction of the lattice. -/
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

def Intermediate (tr : Trajectory) (i : ℕ) (f : ℕ → ℕ) : Prop :=
  Tendsto f atTop atTop ∧ Vanishing tr i (fun N => 2^(f N+1))

theorem escaping (h : ¬ Late tr i) :
    ∃ f, Intermediate tr i f ∧ ∀ b, ∃ᶠ N in atTop, ¬ capped tr i N (f N) b := by
  obtain ⟨φ,x,t,g,z⟩ := failing_path (X:=fun _ => ℕ)
    (Q:=fun N k b => b ≤ k → capped tr i N k b) (middle tr i) h
  have y (b) : b ≤ x (φ b) ∧ ¬ capped tr i (φ b) (x (φ b)) b :=
    Classical.not_imp.mp (g b)
  have up : Tendsto x atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [(middle_grows tr i).eventually (eventually_ge_atTop n),
      eventually_ge_atTop (φ n)] with N a r
    by_cases u : ∃ k, φ k = N
    · obtain ⟨k,rfl⟩ := u
      exact (t.le_iff_le.mp r).trans (y k).1
    rwa [z N u]
  have thin : Thin (fun N => testOrder (tr.size i N) (x N)) (sites tr i) := by
    intro m
    obtain ⟨b,e⟩ := cap_large tr i m
    filter_upwards [middle_thin tr i m,cap_mono tr i,e,eventually_ge_atTop (φ b)]
      with N w a q r
    by_cases u : ∃ k, φ k = N
    · obtain ⟨k,rfl⟩ := u
      exact lt_of_not_ge (fun s => (y k).2 (a _ (t.le_iff_le.mp r) (q _ s)))
    rwa [z N u]
  refine ⟨x,⟨up,drop_cap thin⟩,fun b => ?_⟩
  apply not_eventually.mp
  intro q
  obtain ⟨k,d,o,p⟩ := ((eventually_ge_atTop b).and (t.tendsto_atTop.eventually
    ((cap_mono tr i).and q))).exists
  exact (y k).2 (o _ d p)

#print axioms LinkVolume.Intermediate
#print axioms LinkVolume.escaping

end LinkVolume
end
