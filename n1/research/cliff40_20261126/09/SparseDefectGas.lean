import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SparseDefectGas

/-- A finite collection of disjoint center packets, each of cardinal N,
pays at least |I| N centers in the cover. The geometric construction of
the packets on the native torus is in the companion written proof. -/
theorem center_packing {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    (I : Finset ι) (C : Finset σ) (P : ι → Finset σ) (N : ℕ)
    (hP : ∀ i ∈ I, P i ⊆ C) (hN : ∀ i ∈ I, N ≤ (P i).card)
    (hd : (I : Set ι).PairwiseDisjoint P) :
    I.card * N ≤ C.card := by
  calc
    _ = ∑ i ∈ I, N := by simp
    _ ≤ ∑ i ∈ I, (P i).card := Finset.sum_le_sum hN
    _ = (I.biUnion P).card := (Finset.card_biUnion hd).symm
    _ ≤ C.card := Finset.card_le_card (Finset.biUnion_subset.mpr hP)

/-- The spacing exponent pays k repeated relative-normalization costs
termwise, without any comparison of signed partition values. -/
theorem spacing_repayment (κ : ℝ) (hκ : 0 ≤ κ) (k N c : ℕ)
    (hc : k*N ≤ c) :
    Real.exp (-κ*(c:ℝ)) ≤ (Real.exp (-κ*(N:ℝ)))^k := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hh : (k:ℝ)*(N:ℝ) ≤ c := by exact_mod_cast hc
  nlinarith [mul_nonneg hκ (sub_nonneg.mpr hh)]

/-- When rooting the inverse series at a site that occurs in at least one
factor, its extra multiplicity n+1 is paid by this exact geometric sum. -/
theorem inverse_root_series (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) :
    (∑' n : ℕ, ((n+1:ℕ):ℝ)*q^n) = 1/(1-q)^2 := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg h0]
  simpa using tsum_choose_mul_geometric_of_norm_lt_one 1 hnorm

theorem inverse_root_bound (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1/2) :
    (∑' n : ℕ, ((n+1:ℕ):ℝ)*q^n) ≤ 4 := by
  rw [inverse_root_series q h0 (by linarith)]
  have hp : 0 < (1-q)^2 := sq_pos_of_pos (by linarith)
  apply (div_le_iff₀ hp).2
  nlinarith [sq_nonneg (q-1/2)]

#print axioms center_packing
#print axioms spacing_repayment
#print axioms inverse_root_series
#print axioms inverse_root_bound
end SparseDefectGas
