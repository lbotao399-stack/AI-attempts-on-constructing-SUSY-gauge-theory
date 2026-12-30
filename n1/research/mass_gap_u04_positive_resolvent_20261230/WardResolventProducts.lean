import XuGap.WardResolventScalar
import XuGap.WardGramRank

/-!
# Scalar inequalities multiplied over all singular slots

The spectrum enters symmetrically, with no ordering and no gap
assumption. The trace representation is proved separately.
-/

noncomputable section
open scoped BigOperators
open XuGap.WardGram
namespace XuGap.WardResolvent

variable {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (n : ℕ) (t : ℝ)

def penalty := (∑ i, series n (fraction A 1 t i)) / 4

def tilted := pressure A 1 t * Real.exp (-penalty A n t)

theorem penalty_nonneg (ht : 0 < t) : 0 ≤ penalty A n t :=
  div_nonneg (Finset.sum_nonneg fun i _ =>
    series_ge n (fraction_range A 1 t ht i).1) (by norm_num)

theorem tilted_nonneg : 0 ≤ tilted A n t :=
  mul_nonneg (pressure_nonneg _ _ _) (Real.exp_pos _).le

theorem tilted_power :
    tilted A n t ^ (4*(n+1)) = ∏ i, compensated n (levels A i) (t^2) := by
  have h : (4 * (n+1) : ℕ) * (-penalty A n t) =
      ∑ i, -(((n:ℝ)+1) * series n (fraction A 1 t i)) := by
    rw [penalty, Finset.sum_neg_distrib, ← Finset.mul_sum]
    push_cast
    ring
  rw [tilted,mul_pow, ← Real.exp_nat_mul,h,Real.exp_sum,
    show (4*(n+1):ℕ) = 4*1*(n+1) by omega, pow_mul,
    pressure_pow A Nat.one_pos, ← Finset.prod_pow,← Finset.prod_mul_distrib]
  simp only [compensated,fraction,band,pow_one,mul_one]

theorem slot_bounds (ht : 0 < t) (i : I) :
    band A (n+1) (shrink n * t) i ≤ compensated n (levels A i) (t^2) ∧
    compensated n (levels A i) (t^2) ≤ band A (n+1) t i := by
  have h := pair_bounds n (levels_nonneg A i) (sq_pos_of_pos ht)
  rw [← pow_mul] at h
  rw [band,band,mul_pow]
  exact h

theorem sandwich (ht : 0 < t) :
    pressure A (n+1) (shrink n * t) ≤ tilted A n t ∧
    tilted A n t ≤ pressure A (n+1) t := by
  have k : 4*(n+1) ≠ 0 := by omega
  constructor
  · apply le_of_pow_le_pow_left₀ k (tilted_nonneg A n t)
    rw [pressure_pow A (Nat.succ_pos n), tilted_power]
    exact Finset.prod_le_prod (fun i _ => band_nonneg _ _ _ _) fun i _ =>
      (slot_bounds A n t ht i).1
  · apply le_of_pow_le_pow_left₀ k (pressure_nonneg _ _ _)
    rw [pressure_pow A (Nat.succ_pos n), tilted_power]
    exact Finset.prod_le_prod (fun i _ => (band_nonneg _ _ _ _).trans
      (slot_bounds A n t ht i).1) fun i _ => (slot_bounds A n t ht i).2

#print axioms XuGap.WardResolvent.penalty
#print axioms XuGap.WardResolvent.tilted
#print axioms XuGap.WardResolvent.penalty_nonneg
#print axioms XuGap.WardResolvent.tilted_nonneg
#print axioms XuGap.WardResolvent.tilted_power
#print axioms XuGap.WardResolvent.slot_bounds
#print axioms XuGap.WardResolvent.sandwich

end XuGap.WardResolvent
