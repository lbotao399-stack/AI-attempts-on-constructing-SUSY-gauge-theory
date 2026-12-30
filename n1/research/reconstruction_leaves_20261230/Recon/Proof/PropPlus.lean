import Recon.Stmt.Free
import Recon.Proof.ProductTools

/-!
# The node `PropPlus`: the propagator without `μ̄_-`

At `μ̄_- = 0` the form `bt u` is `(z̄₀ μ₀ + z̄₁ μ₁) μ̄_+`; the binomial theorem gives the coefficient.
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-- The exponents `(i, j)` in `μ` and `(0, k)` in `μ̄`. -/
def ex (i j k : ℕ) : Fin 2 ⊕ Fin 2 →₀ ℕ := Finsupp.single (.inl 0) i + Finsupp.single (.inl 1) j + Finsupp.single (.inr 1) k

theorem ex_monomial (i j k : ℕ) (r : ℂ) : MvPolynomial.monomial (ex i j k) r = .C r * (μ 0 ^ i * μ 1 ^ j * μb 1 ^ k) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  simp [Fintype.prod_sum_type, Fin.prod_univ_two, ex]

theorem coeff_binom (a b : ℂ) (i j : ℕ) :
    (((.C a * μ 0 + .C b * μ 1) * μb 1 : Spin) ^ (i + j)).coeff (ex i j (i + j)) = a ^ i * b ^ j * (i + j).choose i := by
  have e (k : ℕ) (hk : k ∈ Finset.range (i + j + 1)) : ((.C a * μ 0) ^ k * (.C b * μ 1) ^ (i + j - k) * ((i + j).choose k : Spin)) * μb 1 ^ (i + j) =
      MvPolynomial.monomial (ex k (i + j - k) (i + j)) (a ^ k * b ^ (i + j - k) * (i + j).choose k) := by
    rw [ex_monomial]; simp only [map_mul, map_pow, map_natCast]; ring
  rw [mul_pow, add_pow, Finset.sum_mul, Finset.sum_congr rfl e, MvPolynomial.coeff_sum, Finset.sum_eq_single i]
  · rw [MvPolynomial.coeff_monomial, Nat.add_sub_cancel_left, if_pos rfl]
  · intro k _ hk
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro h
    exact hk (by simpa [ex] using DFunLike.congr_fun h (.inl 0))
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- **The node `PropPlus`.** -/
theorem propPlus : PropPlus := fun u i j => by
  have m : (μ 0 ^ i * μ 1 ^ j * μb 1 ^ (i + j) : Spin) = MvPolynomial.monomial (ex i j (i + j)) 1 := by rw [ex_monomial, map_one, one_mul]
  have h₀ : ex i j (i + j) (.inl 0) = i := by simp [ex]
  have h₁ : ex i j (i + j) (.inl 1) = j := by simp [ex]
  have h₂ : ex i j (i + j) (.inr 0) = 0 := by simp [ex]
  have h₃ : ex i j (i + j) (.inr 1) = i + j := by simp [ex]
  have b : r0 (bt u) = (.C (starRingEnd ℂ (z u 0)) * μ 0 + .C (starRingEnd ℂ (z u 1)) * μ 1) * μb 1 := by
    rw [r0_bt, (y_eq u).1, (y_eq u).2, map_neg]; ring
  have c : ((i + j).choose i : ℂ) * i.factorial * j.factorial = (i + j).factorial := by
    rw [Nat.choose_symm_add]; exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
  have f : ((i + j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [m, prop_monomial, h₀, h₁, ← coeff_r0 _ _ h₂, map_pow, b, coeff_binom, one_mul]
  simp only [Fintype.prod_sum_type, Fin.prod_univ_two, h₀, h₁, h₂, h₃, Nat.factorial_zero, Nat.cast_one, one_mul]
  have g : (-1 : ℂ) ^ (i + j) * (i.factorial * j.factorial * (i + j).factorial) / (i + j).factorial =
      (-1) ^ (i + j) * (i.factorial * j.factorial) := by
    rw [← mul_assoc, mul_div_cancel_right₀ _ f]
  rw [g]
  refine congrArg (· / _) ?_
  linear_combination (-1) ^ (i + j) * starRingEnd ℂ (z u 0) ^ i * starRingEnd ℂ (z u 1) ^ j * c

example : PropPlus := propPlus

end Recon.Free

#print axioms Recon.Free.propPlus
