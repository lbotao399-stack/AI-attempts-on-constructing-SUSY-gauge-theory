import LinkVolume.Vanishing
import SeaDisk.PowersOfTwo

/-! A default dyadic path tending to infinity with vanishing order per site. No monotonicity of the lattice refinements is required. -/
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

def middle (tr : Trajectory) (i N : ℕ) := (tr.size i N).log2

theorem fine_size (tr : Trajectory) (i k : ℕ) :
    ∀ᶠ N in atTop, k < tr.size i N := by
  filter_upwards [sites_grow tr i (k^4)] with N h
  exact lt_of_not_ge fun e => not_lt_of_ge (Nat.pow_le_pow_left e 4) h

theorem middle_grows (tr : Trajectory) (i : ℕ) : Tendsto (middle tr i) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [fine_size tr i (2^k)] with N h
  exact (Nat.le_log2 (NeZero.ne _)).mpr h.le

theorem middle_thin (tr : Trajectory) (i : ℕ) :
    Thin (fun N => testOrder (tr.size i N) (middle tr i N)) (sites tr i) := by
  intro m
  filter_upwards [fine_size tr i (m*2)] with N h
  have w : 0 < tr.size i N := NeZero.pos _
  have t : testOrder (tr.size i N) (middle tr i N) ≤ 2*tr.size i N := by
    apply (min_le_right _ _).trans
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le w.ne')
  apply lt_of_le_of_lt (Nat.mul_le_mul_left m t)
  rw [← mul_assoc]
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h w)
  rw [← pow_two]
  exact Nat.pow_le_pow_right w (by decide : 2 ≤ 4)

#print axioms LinkVolume.middle
#print axioms LinkVolume.fine_size
#print axioms LinkVolume.middle_grows
#print axioms LinkVolume.middle_thin

end LinkVolume
end
