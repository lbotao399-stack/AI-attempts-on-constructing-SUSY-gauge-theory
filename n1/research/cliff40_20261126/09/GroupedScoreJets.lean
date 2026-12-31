import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace GroupedScoreJets

/-- Truncated polynomial rather than the full exponential pays a logarithmic
per-bond fee at any fixed test order. -/
theorem truncated_exp_le (L : ℝ) (hL : 0 ≤ L) (r : ℕ) :
    (∑ k ∈ Finset.range (r+1), L^k / (k.factorial : ℝ)) ≤
       (r+1 : ℝ) * (1+L)^r := by
  have hbase : 1 ≤ 1+L := by linarith
  have hpow : 0 ≤ (1+L)^r := pow_nonneg (by linarith) _
  calc
    _ ≤ ∑ k ∈ Finset.range (r+1), (1+L)^r := by
      apply Finset.sum_le_sum
      intro k hk
      have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hkF : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
      calc
        _ ≤ L^k := div_le_self (pow_nonneg hL _) hkF
        _ ≤ (1+L)^k := pow_le_pow_left₀ hL (by linarith) _
        _ ≤ (1+L)^r := pow_le_pow_right₀ hbase hkr
    _ = _ := by simp

/-- The same joint event pays old warnings and new bad bonds; no restriction
on derivative multiplicity is needed once bonds have distinct labels. -/
theorem warning_capacity (old bad union : ℕ)
    (hOld : old ≤ union) (hBad : bad ≤ 4*union) :
    (old : ℝ)/2 + (bad : ℝ)/8 ≤ (union : ℝ) := by
  have hO : (old : ℝ) ≤ union := by exact_mod_cast hOld
  have hB : (bad : ℝ) ≤ 4*(union : ℝ) := by exact_mod_cast hBad
  linarith

/-- A logarithmic fee for every bond witnessed by a seed; no fractional
reserve per derivative is consumed. -/
theorem packet_capacity (n c shares : ℕ) (hn : n ≤ c*shares)
    (logFee : ℝ) (hfee : 0 ≤ logFee) :
    (n : ℝ)*logFee ≤ (c : ℝ)*logFee*(shares : ℝ) := by
  have hh : (n : ℝ) ≤ (c : ℝ)*(shares : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ ((c : ℝ)*(shares : ℝ))*logFee := mul_le_mul_of_nonneg_right hh hfee
    _ = _ := by ring

/-- Centering the noise logarithm by a deterministic factor keeps only
the product of the direction difference and physical pin defect. -/
theorem centered_product {R : Type*} [Ring R] (E Q : R) :
    (E*Q-Q) - (E-1) = (E-1)*(Q-1) := by noncomm_ring

#print axioms truncated_exp_le
#print axioms warning_capacity
#print axioms packet_capacity
#print axioms centered_product

end GroupedScoreJets
