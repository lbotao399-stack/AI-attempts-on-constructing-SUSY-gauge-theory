import SeaDisk.WeightedLine

/-! Factorial coefficients are exactly the original readings of the globally ordered powers, with arbitrary external prefix. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open BoundaryWords ThermalWords PairedWords TwistedVacuum
variable {n : ℕ} [NeZero n] {i j : Slot n} {T R : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {k l r : ℕ}
open Polynomial Finset
variable {U : Config n} {z : ℂ} {β : ℝ}

theorem marked_value (U : Config n) (T : Obs n) (k : ℕ) :
    jetAt (marked U T) k = orderedValue U T k := by
  induction k using Nat.strong_induction_on generalizing T with
  | h k ih =>
    cases k with
    | zero => rw [marked_zero,orderedValue,contracted,pow_zero,ordered_unit,mul_one]
    | succ k =>
      rw [jet_step (pairCount n),marked_lower,ordered_recur,ih k (by omega),ih k (by omega),
        ih (k-1) (by omega)]

theorem physical_scale (U : Config n) (e : 1-z ≠ 0) :
    varied U z = (1-z) • (overlap U + (z/(1-z)) • (1:Op n)) := by
  rw [varied,smul_add,smul_smul,mul_div_cancel₀ _ e]
  module

theorem scaled_monomial (e : 1-z ≠ 0) (b : k ≤ l) :
    (physicalMonomial l k).eval z = (1-z)^l *
      ((z/(1-z))^k / (k.factorial:ℂ)) := by
  rw [physicalMonomial,eval_mul,eval_C,eval_mul,eval_pow,eval_X,eval_pow,eval_sub,
    eval_one,eval_X,div_pow,← Nat.sub_add_cancel b,pow_add]
  rw [div_eq_mul_inv _ (k.factorial:ℂ),← mul_assoc,
    mul_assoc ((1-z)^(l-k)) ((1-z)^k),← mul_assoc ((1-z)^k),mul_div_cancel₀ _ (pow_ne_zero k e),Nat.add_sub_cancel]
  ring

theorem marked_bare (U : Config n) (e : 1-z ≠ 0) :
    (marked U 1).eval z = bare (varied U z) := by
  rw [marked,eval_finset_sum,physical_scale U e,scale_bare,additive_expansion,mul_sum]
  apply sum_congr rfl
  intro j t
  rw [eval_mul,eval_C,one_mul,scaled_monomial e (Nat.lt_succ_iff.mp (mem_range.mp t)),
    mul_left_comm]

#print axioms SeaDisk.marked_value
#print axioms SeaDisk.physical_scale
#print axioms SeaDisk.scaled_monomial
#print axioms SeaDisk.marked_bare

end SeaDisk
end
