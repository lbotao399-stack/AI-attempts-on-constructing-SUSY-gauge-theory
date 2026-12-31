import LinkVolume.FiniteSign
import LinkVolume.ExtraMargin

/-! An explicit count of terms for each accuracy. The depth grows with the number of sites, even for a single fixed word. -/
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

def depth (r : ℝ) : ℕ := ⌈1024 * Real.log (256/r)⌉₊

theorem decay_bound (d : ℕ) :
    (1023/1024:ℝ)^d ≤ Real.exp (-(d:ℝ)/1024) := by
  rw [show -(d:ℝ)/1024 = (d:ℝ)*(-1/1024) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-1/1024)]) d

theorem depth_enough (p : 0 < r) (a : depth r ≤ d) :
    256*(1023/1024:ℝ)^d ≤ r := by
  have h : 1024*Real.log (256/r) ≤ (d:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr a)
  have t : Real.exp (-(d:ℝ)/1024) ≤ Real.exp (-Real.log (256/r)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg,Real.exp_log (by positivity)] at t
  apply (mul_le_mul_of_nonneg_left ((decay_bound d).trans t) (by norm_num : (0:ℝ) ≤ 256)).trans_eq
  rw [inv_div]
  ring

theorem margin_pos (tr : Trajectory) (i N l : ℕ) : 0 < margin tr i N l :=
  pow_pos (tr.a_pos N) _

theorem deep_cut (β : ℝ) (p : 0 < r) (a : depth r ≤ d) :
    Near (n:=n) β (finiteOverlap d) r :=
  fun _ h => (finite_bound h d).trans (depth_enough p a)

#print axioms LinkVolume.depth
#print axioms LinkVolume.decay_bound
#print axioms LinkVolume.depth_enough
#print axioms LinkVolume.margin_pos
#print axioms LinkVolume.deep_cut

end LinkVolume
end
