import BoundaryWords.Interior
import ThermalWords.LocalAction

/-! The polynomial trace splits exactly before any bounds. Both halves are continuous functions on all link fields. -/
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

def modeSum (d : ℕ) (F : ℕ → Config n → ℝ) (U : Config n) :=
  4 * ∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (d+1),
    weightMode i * weightMode j * F (Nat.dist i j) U

def bulk (a : Fin 4) (u : ℝ) (d : ℕ) (U : Config n) := u/2 * modeSum d (deepPart a) U

def surface (a : Fin 4) (u : ℝ) (d : ℕ) (U : Config n) := u/2 * modeSum d (edgePart a) U

theorem separate_trace (a : Fin 4) (d : ℕ) (U : Config n) :
    traceCut d U = modeSum d (deepPart a) U + modeSum d (deepPart a) (mirror a U) +
      modeSum d (edgePart a) U := by
  simp only [traceCut,modeSum,split_mode a,mul_add,Finset.sum_add_distrib]

theorem cut_split (a : Fin 4) (β u : ℝ) (d : ℕ) (U : Config n) :
    actionCut β β u d U =
      bulk a u d U + bulk a u d (mirror a U) + surface a u d U := by
  rw [actionCut,sub_self,zero_mul,zero_add,separate_trace a,mul_add,mul_add]
  rfl

omit [NeZero n] in
theorem modeSum_cont {F : ℕ → Config n → ℝ} (h : ∀ k, Continuous (F k)) (d : ℕ) :
    Continuous (modeSum d F) :=
  continuous_const.mul (continuous_finset_sum _ fun i _ =>
    continuous_finset_sum _ fun j _ => continuous_const.mul (h (Nat.dist i j)))

#print axioms BoundaryWords.modeSum
#print axioms BoundaryWords.bulk
#print axioms BoundaryWords.surface
#print axioms BoundaryWords.separate_trace
#print axioms BoundaryWords.cut_split
#print axioms BoundaryWords.modeSum_cont

end BoundaryWords
end
