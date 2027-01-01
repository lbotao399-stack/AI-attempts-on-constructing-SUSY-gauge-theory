import BoundaryWords.Harmonics
import PairedWords.HalfPeriod

/-! A change of lattice origin preserves the even Wilson mode traces, with the actual spin seam signs. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a μ : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
open LatticeMove
variable (τ : Move n)

theorem reduced_move (H : Op n) : τ.conj (reduced H) = reduced (τ.conj H) := by
  rw [reduced,reduced,map_smul,map_sub,map_smul,τ.conj_one,τ.conj_pow]

theorem harmonic_move (H : Op n) (k : ℕ) :
    τ.conj (ThermalWords.harmonic H k) = ThermalWords.harmonic (τ.conj H) k := by
  induction k using Nat.twoStepInduction with
  | zero => exact τ.conj_one
  | one => exact reduced_move τ H
  | more k c e =>
    simp only [ThermalWords.harmonic,map_sub,map_smul,τ.conj_mul,reduced_move,c,e]

theorem trace_move (H : Op n) : (τ.conj H).trace = H.trace := by
  apply Fintype.sum_equiv τ.slot
  intro i
  simp only [Matrix.diag_apply,τ.conj_apply,τ.sgn_sq,one_mul]

theorem mode_move (U : Config n) (k : ℕ) : modeTrace k (τ.cfg U) = modeTrace k U := by
  rw [modeTrace,modeTrace,← τ.conj_H,← harmonic_move,trace_move]

#print axioms BoundaryWords.reduced_move
#print axioms BoundaryWords.harmonic_move
#print axioms BoundaryWords.trace_move
#print axioms BoundaryWords.mode_move

end BoundaryWords
end
