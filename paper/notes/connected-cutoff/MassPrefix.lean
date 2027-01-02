import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Real.Basic

/-! # Truncating the Gram product

Retain the constant coefficient on a chosen subset of spectral factors,
and the entire polynomial on its complement. The latter has value one at
one, and degree at most twice the number of omitted indices.
-/
namespace Paper.Occupied
open Polynomial
noncomputable section
variable {P Q : Polynomial ℝ}

/-- Sum of the coefficients through degree k, inclusive. -/
def massPrefix (P : Polynomial ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), P.coeff j

theorem massPrefix_nonneg (hp : ∀ j, 0 ≤ P.coeff j) (k : ℕ) :
    0 ≤ massPrefix P k :=
  Finset.sum_nonneg fun i _ => hp i

theorem massPrefix_mono (hp : ∀ j, 0 ≤ P.coeff j) {k l : ℕ} (hkl : k ≤ l) :
    massPrefix P k ≤ massPrefix P l :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hkl))
    (fun i _ _ => hp i)

theorem massPrefix_mul (P Q : Polynomial ℝ) (k : ℕ) :
    massPrefix (P*Q) k =
      ∑ i ∈ Finset.range (k+1), P.coeff i * massPrefix Q (k-i) := by
  unfold massPrefix
  simp_rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => P.coeff i * Q.coeff j), Nat.succ_eq_add_one]
  rw [Finset.sum_range_diag_flip (k+1) (fun i j => P.coeff i * Q.coeff j)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.succ_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), Finset.mul_sum]

theorem massPrefix_mul_le (hp : ∀ j, 0 ≤ P.coeff j) (hq : ∀ j, 0 ≤ Q.coeff j)
    (k : ℕ) : massPrefix (P*Q) k ≤ massPrefix P k * massPrefix Q k := by
  rw [massPrefix_mul]
  unfold massPrefix
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (massPrefix_mono hq (Nat.sub_le k i)) (hp i)

theorem coeff_zero_mul_massPrefix_le (hp : ∀ j, 0 ≤ P.coeff j)
    (hq : ∀ j, 0 ≤ Q.coeff j) (k : ℕ) :
    P.coeff 0 * massPrefix Q k ≤ massPrefix (P*Q) k := by
  rw [massPrefix_mul]
  exact Finset.single_le_sum (f := fun i => P.coeff i * massPrefix Q (k-i))
    (fun i _ => mul_nonneg (hp i) (massPrefix_nonneg hq _))
    (Finset.mem_range.mpr (Nat.succ_pos k))

private theorem coeff_one_nonneg (j : ℕ) : 0 ≤ (1 : Polynomial ℝ).coeff j := by
  rw [coeff_one]
  split
  · exact zero_le_one
  · exact le_rfl

private theorem coeff_mul_nonneg (hp : ∀ j, 0 ≤ P.coeff j)
    (hq : ∀ j, 0 ≤ Q.coeff j) (j : ℕ) : 0 ≤ (P*Q).coeff j := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (hp _) (hq _)

private theorem coeff_pow_nonneg (hp : ∀ j, 0 ≤ P.coeff j) (m : ℕ) :
    ∀ j, 0 ≤ (P^m).coeff j := by
  induction m with
  | zero => rw [pow_zero]; exact coeff_one_nonneg
  | succ m ih => rw [pow_succ]; exact coeff_mul_nonneg ih hp

theorem massPrefix_pow_le (hp : ∀ j, 0 ≤ P.coeff j) (k m : ℕ) :
    massPrefix (P^m) k ≤ (massPrefix P k)^m := by
  induction m with
  | zero => simp [massPrefix, coeff_one]
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (massPrefix_mul_le (coeff_pow_nonneg hp m) hp k).trans
      (mul_le_mul_of_nonneg_right ih (massPrefix_nonneg hp k))

/-- The product on a subset is bounded by the fourth power of a short
coefficient sum, even when some Gram eigenvalues vanish. -/
theorem subset_gram_prefix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (h0 : ∀ i, 0 ≤ d i) (h1 : ∀ i, d i ≤ 1)
    (hp : ∀ j, 0 ≤ P.coeff j)
    (he : P^4 = ∏ i, (C (d i) + C (1-d i)*X^2)) (s : Finset ι) :
    (∏ i ∈ s, d i) ≤ (massPrefix P (2 * (Fintype.card ι - s.card)))^4 := by
  let F := fun i => C (d i) + C (1-d i)*X^2
  let A := ∏ i ∈ s, F i
  let B := ∏ i ∈ sᶜ, F i
  let k := 2 * (Fintype.card ι - s.card)
  have hF (t : Finset ι) : ∀ j, 0 ≤ (∏ i ∈ t, F i).coeff j := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact coeff_one_nonneg
    | @insert i t hit ih =>
      rw [Finset.prod_insert hit]
      refine coeff_mul_nonneg (fun j => ?_) ih
      unfold F
      rw [coeff_add, coeff_C, coeff_C_mul_X_pow]
      apply add_nonneg
      · split
        · exact h0 i
        · exact le_rfl
      · split
        · exact sub_nonneg.mpr (h1 i)
        · exact le_rfl
  have hA : A.coeff 0 = ∏ i ∈ s, d i := by
    rw [coeff_zero_eq_eval_zero]
    simp [A, F, eval_prod]
  have hd : B.natDegree ≤ k := by
    calc
      _ ≤ ∑ i ∈ sᶜ, (F i).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _i ∈ sᶜ, (2 : ℕ) := by
        refine Finset.sum_le_sum fun i _ => natDegree_add_le_of_degree_le ?_
          ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 2))
        simp
      _ = k := by rw [Finset.sum_const, Finset.card_compl, smul_eq_mul, mul_comm]
  have hB : massPrefix B k = 1 := by
    have hB1 : B.eval 1 = 1 := by simp [B, F, eval_prod]
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)] at hB1
    simpa only [one_pow, mul_one, massPrefix] using hB1
  have hAB : A*B = P^4 := (Finset.prod_mul_prod_compl s F).trans he.symm
  calc
    _ = A.coeff 0 * massPrefix B k := by rw [hA, hB, mul_one]
    _ ≤ massPrefix (A*B) k := coeff_zero_mul_massPrefix_le (hF s) (hF sᶜ) k
    _ = massPrefix (P^4) k := by rw [hAB]
    _ ≤ _ := massPrefix_pow_le hp k 4

end
end Paper.Occupied
