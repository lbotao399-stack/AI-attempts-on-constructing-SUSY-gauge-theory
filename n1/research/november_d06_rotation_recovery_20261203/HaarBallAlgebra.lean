import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite/scalar receipts for the Haar-ball contraction argument.
No Haar integration, representation-theoretic estimate or Wilson-law claim
is made by these statements alone. -/
open scoped BigOperators

namespace D06.HaarBall

/-- Exact convex-minorization gain, allowing signed (or complex/vector) averages.
The second summand has the original unit-ball bound. -/
theorem minorization_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h k : E) (α d : ℝ) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hh : ‖h‖ ≤ 1-d) (hk : ‖k‖ ≤ 1) :
    ‖α • h + (1-α) • k‖ ≤ 1-α*d := by
  calc
    _ ≤ ‖α • h‖ + ‖(1-α) • k‖ := norm_add_le _ _
    _ = α*‖h‖ + (1-α)*‖k‖ := by
      simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα,
        abs_of_nonneg (sub_nonneg.mpr hα1)]
    _ ≤ α*(1-d) + (1-α)*1 := add_le_add
      (mul_le_mul_of_nonneg_left hh hα) (mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hα1))
    _ = _ := by ring

/-- A finite character average loses at least the deficit of one weight,
divided by the dimension. -/
theorem average_one_deficit {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (i : ι) (hi : i ∈ s) (d : ℝ) (h : ∀ j ∈ s, c j ≤ 1)
    (hd : c i ≤ 1-d) :
    (∑ j ∈ s, c j) ≤ (s.card : ℝ)-d := by
  classical
  have hsum : ∑ j ∈ s.erase i, c j ≤ ∑ j ∈ s.erase i, (1:ℝ) :=
    Finset.sum_le_sum (fun j hj => h j (Finset.mem_of_mem_erase hj))
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have hcard : ((s.erase i).card : ℝ)+1 = s.card := by
    exact_mod_cast Finset.card_erase_add_one hi
  rw [← Finset.sum_erase_add _ _ hi]
  linarith

/-- The extreme squared weight (n-1)^2 alone yields a dimension-independent
quadratic bound once all other deficits are nonnegative. -/
theorem extreme_weight (n : ℝ) (hn : 2 ≤ n) :
    (n-1)^2 / n ≥ 1/2 := by
  have hp : 0 < n := by linarith
  apply (le_div_iff₀ hp).2
  nlinarith [mul_nonneg (show 0≤n-2 by linarith) (show 0≤n-1/2 by linarith)]

/-- If all squared phase deficits are nonnegative and an extreme weight
contributes the stated amount, the normalization does not erase the gain. -/
theorem quadratic_character_average (n Q c θ : ℝ) (hn : 2 ≤ n)
    (hc : 0 ≤ c) (hQ : c*θ^2*(n-1)^2 ≤ Q) :
    c*θ^2/2 ≤ Q/n := by
  have hp : 0 < n := by linarith
  have he := (le_div_iff₀ hp).1 (extreme_weight n hn)
  apply (le_div_iff₀ hp).2
  have hh := mul_le_mul_of_nonneg_left he (mul_nonneg hc (sq_nonneg θ))
  linarith only [hQ, hh, show c*θ^2/2*n = c*θ^2*(1/2*n) by ring]

/-- Exact product contraction without probabilistic independence assumptions:
the premises are the individually valid successive scalar bounds. -/
theorem prod_contraction {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (α d : ℝ) (_hαd : α*d ≤ 1) (h : ∀ i ∈ s, |g i| ≤ 1-α*d) :
    |∏ i ∈ s, g i| ≤ (1-α*d)^s.card := by
  classical
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _i ∈ s, (1-α*d) := Finset.prod_le_prod₀
      (fun i _ => abs_nonneg (g i)) h
    _ = _ := by simp

/-- Union-cover counting step in a greedy separated packing.
Here the cover is supplied by maximality of the chosen set. -/
theorem packing_card {ι κ : Type*} [DecidableEq ι] (s : Finset κ)
    (candidate : Finset ι) (excluded : κ → Finset ι) (M : ℕ)
    (hcover : candidate ⊆ s.biUnion excluded)
    (hsize : ∀ i ∈ s, (excluded i).card ≤ M) :
    candidate.card ≤ s.card*M := by
  classical
  have hUnion : (s.biUnion excluded).card ≤ ∑ i ∈ s, (excluded i).card := by
    clear hcover hsize
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)
  calc
    candidate.card ≤ (s.biUnion excluded).card := Finset.card_le_card hcover
    _ ≤ ∑ i ∈ s, (excluded i).card := hUnion
    _ ≤ ∑ _i ∈ s, M := Finset.sum_le_sum hsize
    _ = _ := by simp

/-- Good/bad signed ratio restoration with the original scalar denominator. -/
theorem restore_ratio (Z Zg Ng Nb ρ ε : ℝ) (hZ : 0 < Z)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hε : 0 ≤ ε)
    (hZg : Zg ≤ (1+ε)*Z) (hg : |Ng| ≤ ρ*Zg) (hb : |Nb| ≤ ε*Z) :
    |Ng+Nb| / Z ≤ ρ+2*ε := by
  apply (div_le_iff₀ hZ).2
  calc
    |Ng+Nb| ≤ |Ng|+|Nb| := abs_add_le _ _
    _ ≤ ρ*Zg+ε*Z := add_le_add hg hb
    _ ≤ ρ*((1+ε)*Z)+ε*Z := add_le_add
      (mul_le_mul_of_nonneg_left hZg hρ) le_rfl
    _ ≤ (ρ+2*ε)*Z := by
      have hh := mul_le_mul_of_nonneg_right hρ1 (mul_nonneg hε hZ.le)
      nlinarith only [hh]

#print axioms minorization_norm
#print axioms average_one_deficit
#print axioms extreme_weight
#print axioms quadratic_character_average
#print axioms prod_contraction
#print axioms packing_card
#print axioms restore_ratio

end D06.HaarBall
