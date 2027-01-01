import Su2Construction.TestData

/-! Order reversal adapted from lattice_moves_20261230/LatticeMove/Mirror.lean,
lines 16–85 at 7b56eecdfacc9c327b71d1d26bb0ee3ee80b19ae
(Hope7Happiness, Claude Opus 5.6). The permutation theorem here uses
the alternating map on rows, with the same slot count. -/
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Torus
open ActualFiniteSU2OverlapU01 OriginalMeasure

theorem orderedWord_star {N k : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (f : Fin k → Fin N → ℂ) :
    star (orderedWord N k A f) = orderedWord N k (A.map star) fun j i => star (f j i) := by
  unfold orderedWord
  by_cases hN : N = 0
  · by_cases hk : k = 0 <;> simp [hN, hk]
  by_cases h : k ≤ N ∧ (N - k) % 2 = 0
  · simp only [hN, h, dif_neg, not_false_eq_true, and_self, if_true, star_div₀, star_sum, star_mul', star_prod, star_pow,
      Matrix.map_apply]
    simp
  · simp [hN, h]

theorem orderedWord_neg {N k : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (f : Fin k → Fin N → ℂ) :
    orderedWord N k (-A) f = (-1) ^ ((N - k) / 2) * orderedWord N k A f := by
  unfold orderedWord
  by_cases hN : N = 0
  · subst hN; simp
  by_cases h : k ≤ N ∧ (N - k) % 2 = 0
  · simp only [hN, h, dif_neg, not_false_eq_true, and_self, if_true]
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [Matrix.neg_apply, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    ring
  · simp [hN, h]

theorem sign_rev (k : ℕ) : Equiv.Perm.sign (Fin.revPerm (n := k)) = (-1) ^ (k * (k - 1) / 2) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  have h : ∀ j : Fin k, ∏ i ∈ Finset.Iio j, (if Fin.revPerm i < Fin.revPerm j then (1 : ℤˣ) else -1) = (-1) ^ j.val := by
    intro j
    rw [Finset.prod_congr rfl (g := fun _ => (-1 : ℤˣ)) fun i hi => ?_]
    · simp
    · have := Finset.mem_Iio.1 hi
      rw [if_neg]
      simp only [Fin.revPerm_apply, Fin.rev_lt_rev]
      exact this.not_lt
  rw [Finset.prod_congr rfl fun j _ => h j, Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i => i),
    Finset.sum_range_id]

/-- The word in the opposite order. -/
theorem orderedWord_rev {N k : ℕ} [NeZero N] (hN : N % 4 = 0) (A : Matrix (Fin N) (Fin N) ℂ) (f : Fin k → Fin N → ℂ) :
    orderedWord N k A (fun j => f j.rev) = orderedWord N k (-A) f := by
  have h := permuted_word A f Fin.revPerm
  simp only [Function.comp_def,Fin.revPerm_apply,Units.smul_def,zsmul_eq_mul] at h
  rw [h, orderedWord_neg, sign_rev]
  by_cases hk : k ≤ N ∧ (N - k) % 2 = 0
  · congr 1
    obtain ⟨p, hp⟩ : ∃ p, k = 2 * p := ⟨k / 2, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q, N = 4 * q := ⟨N / 4, by omega⟩
    subst hp hq
    have e1 : 2 * p * (2 * p - 1) / 2 = p * (2 * p - 1) := by rw [mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
    have e2 : (4 * q - 2 * p) / 2 = 2 * q - p := by omega
    rw [e1, e2]
    push_cast
    have s1 : ((-1 : ℂ)) ^ (p * (2 * p - 1)) = (-1) ^ p := by
      rcases Nat.eq_zero_or_pos p with h0 | h0
      · subst h0; simp
      · rw [mul_comm, pow_mul, Odd.neg_one_pow ⟨p - 1, by omega⟩]
    have s2 : ((-1 : ℂ)) ^ (2 * q - p) = (-1) ^ p := by
      have : p ≤ 2 * q := by omega
      have h3 : ((-1 : ℂ)) ^ (2 * q - p) * (-1) ^ p = 1 := by rw [← pow_add, Nat.sub_add_cancel this, pow_mul]; simp
      have h4 : ((-1 : ℂ)) ^ p * (-1) ^ p = 1 := by rw [← mul_pow]; simp
      exact mul_right_cancel₀ (pow_ne_zero p (by norm_num : (-1 : ℂ) ≠ 0)) (h3.trans h4.symm)
    rw [s1, s2]
  · have z : orderedWord N k A f = 0 := by
      unfold orderedWord
      by_cases h0 : N = 0
      · have : k ≠ 0 := by omega
        simp [h0, this]
      · simp [h0, hk]
    rw [z, mul_zero, mul_zero]

end XuGap.Su2Construction.Torus
end
