import SeaDisk.Growth
import Mathlib.LinearAlgebra.Lagrange

/-! Read a bounded degree polynomial at integer nodes. Only real evaluations are needed to integrate its coefficients. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped BigOperators
open Polynomial
variable {P Q : ℂ[X]} {z y : ℂ} {d k j : ℕ} {r b : ℝ}

def table (d : ℕ) (f : ℕ → ℂ) :=
  Lagrange.interpolate (Finset.range (d+1)) Nat.cast f

def cardinal (d j : ℕ) (z : ℂ) :=
  (Lagrange.basis (Finset.range (d+1)) Nat.cast j).eval z

theorem table_degree (d : ℕ) (f : ℕ → ℂ) : (table d f).natDegree ≤ d := by
  by_cases h : table d f = 0
  · simp [h]
  apply Nat.le_of_lt_succ
  rw [natDegree_lt_iff_degree_lt h,table]
  simpa only [Finset.card_range] using
    (Lagrange.degree_interpolate_lt (s:=Finset.range (d+1)) f Nat.cast_injective.injOn)

theorem by_table (h : P.natDegree ≤ d) :
    P = table d (fun j => P.eval (j:ℂ)) := by
  apply Lagrange.eq_interpolate Nat.cast_injective.injOn
  rw [Finset.card_range]
  exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le h))

theorem table_value (d : ℕ) (f : ℕ → ℂ) (z : ℂ) :
    (table d f).eval z = ∑ j ∈ Finset.range (d+1), f j * cardinal d j z := by
  simp only [table,Lagrange.interpolate_apply,eval_finset_sum,eval_mul,eval_C,cardinal]

theorem by_values (h : P.natDegree ≤ d) (z : ℂ) :
    P.eval z = ∑ j ∈ Finset.range (d+1), P.eval (j:ℂ) * cardinal d j z := by
  conv_lhs => rw [by_table h,table_value]

#print axioms SeaDisk.table
#print axioms SeaDisk.cardinal
#print axioms SeaDisk.table_degree
#print axioms SeaDisk.by_table
#print axioms SeaDisk.table_value
#print axioms SeaDisk.by_values

end SeaDisk
end
