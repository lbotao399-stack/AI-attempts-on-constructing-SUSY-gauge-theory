import SeaDisk.Fugacity
import SeaDisk.Sea

/-! Change between additive fugacity and the original overlap mass by the exact homogeneous factor. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory Polynomial
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords BoundaryWords
open XuGap.ActualU2GaugeMass XuGap.ActualU1SignScalarU01
open LatticeGap hiding Good
open LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n] {U : Config n} {β m t : ℝ}
variable {z : ℂ} {k d j r : ℕ} {A B : Op n}
open Finset
variable {f : Rows (slotCount n) k}

theorem scale_bare (A : Op n) (z : ℂ) :
    bare (z • A) = z ^ pairCount n * bare A := by
  rw [bare,mul_smul_comm,scale_vacuum]
  rfl

theorem additive_operator (U : Config n) (e : 1+z ≠ 0) :
    overlap U + z • (1:Op n) = (1+z) • varied U (z/(1+z)) := by
  rw [varied,smul_add,smul_smul,mul_div_cancel₀ _ e]
  module

theorem multiplicative (n : ℕ) [NeZero n] (β : ℝ) (e : 1+z ≠ 0) :
    combined n β z = (1+z) ^ pairCount n * (sea n β).eval (z/(1+z)) := by
  rw [combined,sea_value,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  rw [additive_operator U e,scale_bare,mul_left_comm]

theorem combine_ratio (n : ℕ) [NeZero n] (β : ℝ) (e : 1+z ≠ 0) :
    (generating n β).eval z =
      (1+z) ^ pairCount n * ((sea n β).eval (z/(1+z)) / denominator (n:=n) β 0) := by
  rw [generating_value,multiplicative n β e,mul_div_assoc]

#print axioms SeaDisk.scale_bare
#print axioms SeaDisk.additive_operator
#print axioms SeaDisk.multiplicative
#print axioms SeaDisk.combine_ratio

end SeaDisk
end
