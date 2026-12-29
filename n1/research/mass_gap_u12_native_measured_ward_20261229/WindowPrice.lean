import XuGap.WindowScalar
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Ring

/-!
# A polynomial cost for replacing one or both ends of all spectral lines

The estimates count occurrences in the ordered word. They have no factor
for the number of singular heights, the dimension or the gauge volume.
-/

noncomputable section
open scoped BigOperators
namespace XuGap.Measured.Window

def price (M : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (n+1 : ℝ) * ((M+1) * price M n)

theorem price_one {M : ℝ} (hM : 0 ≤ M) (n : ℕ) : 1 ≤ price M n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [price]
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg n))
      (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hM) ih)

variable {I R : Type*} [NormedField R]

theorem sum_cost {n k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hk : k ≤ n)
    (f : Fin k → R) (hf : ∀ i, ‖f i‖ ≤ p) :
    ‖∑ i, f i‖ ≤ (n + 1 : ℝ)*p := by
  have h : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
  calc
    _ ≤ ∑ _i : Fin k, p := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hf i)
    _ = (k : ℝ)*p := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (h.trans (le_add_of_nonneg_right zero_le_one)) hp

theorem pair_step {M e P : ℝ} (hM : 0 ≤ M) (he : 0 ≤ e)
    (x y a b : R) (hx : ‖x‖ ≤ M) (hd : ‖x-y‖ ≤ e)
    (hb : ‖b‖ ≤ P) (ht : ‖a-b‖ ≤ P*e) :
    ‖x*a - y*b‖ ≤ ((M+1)*P)*e := by
  calc
    _ = ‖x*(a-b)+(x-y)*b‖ := by congr 1; ring
    _ ≤ ‖x*(a-b)‖ + ‖(x-y)*b‖ := norm_add_le _ _
    _ ≤ M*(P*e)+e*P := by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul hx ht (norm_nonneg _) hM)
          (mul_le_mul hd hb (norm_nonneg _) he)
    _ = _ := by ring

/-- The undamped product and the error obey simultaneous bounds. -/
theorem pairs_cost (a b : I → I → R) {M e : ℝ} (hM : 0 ≤ M) (he : 0 ≤ e)
    (ha : ∀ i j, ‖a i j‖ ≤ M) (hb : ∀ i j, ‖b i j‖ ≤ M)
    (hd : ∀ i j, ‖a i j - b i j‖ ≤ e)
    (n : ℕ) (l : List I) (hl : l.length ≤ n) :
    ‖pairs b l‖ ≤ price M n ∧ ‖pairs a l-pairs b l‖ ≤ price M n*e := by
  induction n generalizing l with
  | zero =>
    have h : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    simp [h, pairs_empty, price, he]
  | succ n ih =>
    have hp : 0 ≤ price M n := zero_le_one.trans (price_one hM n)
    have hM' : 0 ≤ M+1 := add_nonneg hM zero_le_one
    cases l with
    | nil =>
      rw [pairs_empty, pairs_empty, sub_self, norm_zero, norm_one]
      exact ⟨price_one hM _, mul_nonneg (zero_le_one.trans (price_one hM _)) he⟩
    | cons i l =>
      have hl' : l.length ≤ n := Nat.le_of_succ_le_succ hl
      have rec_bound (j : Fin l.length) := ih (l.eraseIdx j.val)
        ((List.eraseIdx_sublist l _).length_le.trans hl')
      rw [pairs_expand, pairs_expand, price, ← Finset.sum_sub_distrib]
      constructor
      · apply sum_cost (mul_nonneg hM' hp) hl'
        intro j
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact mul_le_mul ((hb i _).trans (le_add_of_nonneg_right zero_le_one))
          (rec_bound j).1 (norm_nonneg _) hM'
      · rw [mul_assoc]
        apply sum_cost (mul_nonneg (mul_nonneg hM' hp) he) hl'
        intro j
        rw [mul_assoc, mul_assoc, ← mul_sub, norm_mul, norm_pow, norm_neg, norm_one,
          one_pow, one_mul]
        exact pair_step hM he _ _ _ _ (ha i _) (hd i _) (rec_bound j).1 (rec_bound j).2

theorem price_factor (M : ℝ) (n : ℕ) :
    price M n = (n.factorial : ℝ)*(M+1)^n := by
  induction n with
  | zero => simp [price]
  | succ n ih =>
    rw [price, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

#print axioms XuGap.Measured.Window.price
#print axioms XuGap.Measured.Window.price_one
#print axioms XuGap.Measured.Window.sum_cost
#print axioms XuGap.Measured.Window.pair_step
#print axioms XuGap.Measured.Window.pairs_cost
#print axioms XuGap.Measured.Window.price_factor

end XuGap.Measured.Window
