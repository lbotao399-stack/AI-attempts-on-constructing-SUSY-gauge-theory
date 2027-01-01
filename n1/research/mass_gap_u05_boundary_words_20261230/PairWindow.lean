import BoundaryWords.RelativeRows
import ThermalWords.Remainder

/-! The same dimensionless error controls the paired slots and the residual gauge factor. -/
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
open XuGap.ActualU1SourceWellDefinedU01
variable {m β' : ℝ}

def pairError (n : ℕ) (m u : ℝ) : ℝ := (pairCount n:ℝ) * (Real.exp (-u) / m)

def narrow (n : ℕ) (m u : ℝ) : Prop := 10 * pairError n m u ≤ 1

theorem pairError_nn (n : ℕ) (p : 0 < m) (u : ℝ) : 0 ≤ pairError n m u := by
  unfold pairError
  positivity

theorem pairError_le (n : ℕ) (p : 0 < m) (u : ℝ) (k : ℕ) :
    (((slotCount n-k)/2:ℕ):ℝ) * (Real.exp (-u)/m) ≤ pairError n m u := by
  have e := double_count n
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (by omega : (slotCount n-k)/2 ≤ pairCount n)) (by positivity)

omit [NeZero n] in
theorem narrow_exp (z : narrow n m u) (p : 0 < m) (k : ℕ) :
    Real.exp ((((slotCount n-k)/2:ℕ):ℝ) * (Real.exp (-u)/m)) ≤ 2 := by
  have g := pairError_le n p u k
  let x := (((slotCount n-k)/2:ℕ):ℝ) * (Real.exp (-u)/m)
  have q : 0 ≤ x := by unfold x; positivity
  have e : |x| ≤ 1/2 := by rw [abs_of_nonneg q]; unfold narrow at z; exact g.trans (by linarith)
  change Real.exp x ≤ 2
  linarith [(abs_le.mp (exp_small e)).2]

theorem pairError_floor (n : ℕ) (p : 0 < m) (b : m ≤ 1) (u : ℝ) :
    (pairCount n:ℝ) * Real.exp (-u) ≤ pairError n m u :=
  mul_le_mul_of_nonneg_left (le_div_self (Real.exp_pos _).le p b) (by positivity)

omit [NeZero n] in
theorem narrow_small (z : narrow n m u) (p : 0 < m) (b : m ≤ 1) :
    smallHeatError n u := by
  unfold narrow at z
  unfold smallHeatError
  linarith [pairError_floor n p b u]

#print axioms BoundaryWords.pairError
#print axioms BoundaryWords.narrow
#print axioms BoundaryWords.pairError_nn
#print axioms BoundaryWords.pairError_le
#print axioms BoundaryWords.narrow_exp
#print axioms BoundaryWords.pairError_floor
#print axioms BoundaryWords.narrow_small

end BoundaryWords
end
