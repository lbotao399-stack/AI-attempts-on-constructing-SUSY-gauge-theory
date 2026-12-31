import LinkVolume.SparseTest
import LinkVolume.WordTest
import SeaDisk.Tests

/-! Equivalence at a fixed period. Passing the sparse path test controls all word degrees under the original Haar integral, with a common exponent. -/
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

theorem sparse_sequence (a : SparseTest tr i) : Dyadic tr i := by
  let size := fun N k => testOrder (tr.size i N) k
  have p : Thin (fun N => size N 0) (sites tr i) := by
    intro m
    filter_upwards [sites_grow tr i (m*2)] with N s
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (min_le_right _ _)) s
  apply (path_test (X:=fun _ => ℕ) (size:=size) (fun _ => 0)
    p (cap_mono tr i) (cap_large tr i)).mpr
  intro f t
  have e := drop_cap t
  obtain ⟨b,h⟩ := a f e
  refine ⟨b,?_⟩
  filter_upwards [h,raw_index e] with N r q
  intro _
  simpa only [q.2] using r

theorem sparse_iff (tr : Trajectory) (i : ℕ) : SparseTest tr i ↔ Dyadic tr i :=
  ⟨sparse_sequence,thin_moment⟩

theorem reduce_paths (tr : Trajectory) (i : ℕ) :
    (SparseTest tr i ↔ Exclusion tr i) ∧ (SparseTest tr i ↔ BareTest tr i) ∧
    (SparseTest tr i ↔ WordTest tr i) ∧ (WordTest tr i ↔ AllAbsolute tr i) ∧
    (SparseTest tr i ↔ Uniform tr i) := by
  obtain ⟨e,_,w,b,_,r⟩ := equivalence tr i
  have t := sparse_iff tr i
  have z := (word_iff tr i).symm
  exact ⟨t.trans e,t.trans b,t.trans (w.trans z.symm),z,t.trans r⟩

#print axioms LinkVolume.sparse_sequence
#print axioms LinkVolume.sparse_iff
#print axioms LinkVolume.reduce_paths

end LinkVolume
end
