import VacuumRank.Sampling

/-! The two projections are separately normalized. The marker polynomial
uses the original signs, grouped by the number of regular pairs. -/

namespace VacuumRank

open Polynomial

variable {k : ℕ}

structure Channels (k : ℕ) where
  regular : Matrix (Fin (2*k)) (Fin (2*k)) ℂ
  soft : Matrix (Fin (2*k)) (Fin (2*k)) ℂ
  group : ℕ → ℂ
  law : ∀ z w : ℂ,
    (∑ i ∈ Finset.range (k+1), group i * z^i * w^(k-i)) ^ 2 =
      (z • regular + w • soft).det

noncomputable def series (k : ℕ) (g : ℕ → ℂ) : ℂ[X] :=
  ∑ i ∈ Finset.range (k+1), monomial i (g i)

theorem series_coeff (g : ℕ → ℂ) (i : ℕ) (hi : i ≤ k) :
    (series k g).coeff i = g i := by
  rw [series, Polynomial.finset_sum_coeff]
  simp [coeff_monomial, Nat.lt_succ_of_le hi]

theorem series_eval (g : ℕ → ℂ) (z : ℂ) :
    (series k g).eval z = ∑ i ∈ Finset.range (k+1), g i * z^i := by
  rw [series, eval_finset_sum]
  simp [eval_monomial]

variable (P : Channels k)

theorem mark_regular (z : ℂ) :
    (series k P.group).eval z ^ 2 = (z • P.regular + P.soft).det := by
  rw [series_eval]
  simpa using P.law z 1

theorem mark_soft (z : ℂ) :
    (series k (fun i => P.group (k-i))).eval z ^ 2 =
      (z • P.soft + P.regular).det := by
  rw [series_eval, add_comm (z • P.soft)]
  have h := P.law 1 z
  simp only [one_pow, mul_one, one_smul] at h
  rw [← h]
  congr 1
  rw [← Finset.sum_range_reflect (fun i => P.group i * z^(k-i)) (k+1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.add_sub_cancel]
  have he : k - (k - i) = i := by have := Finset.mem_range.mp hi; omega
  rw [he]

/-- Simultaneous support in two rank tails. No individual matching
is asserted to vanish on their complement. -/
theorem two_ranks (i : ℕ) (hi : i ≤ k) (hne : P.group i ≠ 0) :
    2*i ≤ P.regular.rank ∧ 2*(k-i) ≤ P.soft.rank := by
  constructor
  · by_contra! h
    have hz := channel_zero _ _ _ (mark_regular P) i h
    exact hne ((series_coeff P.group i hi).symm.trans hz)
  · by_contra! h
    have hz := channel_zero _ _ _ (mark_soft P) (k-i) h
    rw [series_coeff _ _ (Nat.sub_le _ _), Nat.sub_sub_self hi] at hz
    exact hne hz

noncomputable def restore (R S : ℝ) (i : ℕ) :=
  P.group i * (R : ℂ)^i * (S : ℂ)^(k-i)

theorem restored_square (R S : ℝ) :
    (∑ i ∈ Finset.range (k+1), restore P R S i) ^ 2 =
      ((R : ℂ) • P.regular + (S : ℂ) • P.soft).det :=
  P.law R S

theorem restored_price {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (h : ∀ a b, ‖P.regular a b‖ + ‖P.soft a b‖ ≤ 2)
    (i : ℕ) (hi : i ≤ k) :
    ‖restore P R S i‖ ≤ price k 2 * interpolation k i * R^i * S^(k-i) := by
  have hg := channel_price _ _ _ (mark_regular P) (by norm_num : (0:ℝ) ≤ 2) h i
  rw [series_coeff _ i hi] at hg
  rw [restore, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hR, abs_of_nonneg hS]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg (by positivity))
    (by positivity)

end VacuumRank

#print axioms VacuumRank.Channels
#print axioms VacuumRank.series
#print axioms VacuumRank.series_coeff
#print axioms VacuumRank.series_eval
#print axioms VacuumRank.mark_regular
#print axioms VacuumRank.mark_soft
#print axioms VacuumRank.two_ranks
#print axioms VacuumRank.restore
#print axioms VacuumRank.restored_square
#print axioms VacuumRank.restored_price
