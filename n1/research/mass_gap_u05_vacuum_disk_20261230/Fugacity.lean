import SeaDisk.Generating

/-! The fugacity polynomial has coefficients equal to the normalized massless moments divided by factorials. -/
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

def generating (n : ℕ) [NeZero n] (β : ℝ) :=
  ∑ j ∈ range (pairCount n+1), C (amplitude n β j/(j.factorial:ℂ)) * X^j

theorem generating_value (n : ℕ) [NeZero n] (β : ℝ) (z : ℂ) :
    (generating n β).eval z = combined n β z / denominator (n:=n) β 0 := by
  rw [combined_moments,generating,eval_finset_sum]
  apply sum_congr rfl
  intro j _
  rw [eval_mul,eval_C,eval_pow,eval_X,div_mul_eq_mul_div,mul_div_assoc]

theorem generating_degree (n : ℕ) [NeZero n] (β : ℝ) :
    (generating n β).natDegree ≤ pairCount n := by
  apply natDegree_sum_le_of_forall_le
  intro j h
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp h))

theorem generating_coeff (β : ℝ) (e : j ≤ pairCount n) :
    (generating n β).coeff j = amplitude n β j/(j.factorial:ℂ) := by
  rw [generating,finset_sum_coeff]
  simp only [coeff_C_mul_X_pow,sum_ite_eq',sum_ite_eq,mem_range,
    Nat.lt_succ_of_le e,ite_true]

theorem generating_unit (e : denominator (n:=n) β 0 ≠ 0) :
    (generating n β).eval 0 = 1 := by
  rw [generating_value,combined_zero,div_self e]

#print axioms SeaDisk.generating
#print axioms SeaDisk.generating_value
#print axioms SeaDisk.generating_degree
#print axioms SeaDisk.generating_coeff
#print axioms SeaDisk.generating_unit

end SeaDisk
end
