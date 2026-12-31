import ScalarCentering.Oscillation

/-! Propagate a top order oscillation down a finite chain of pure derivatives. -/
namespace ScalarCentering
open Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a C : ℝ} {J : ℕ → ℝ → E}

/-- Order n+1 has a modulus on one period. Only pure derivatives are needed. -/
theorem jet_slope (ha : 0 < a) (n : ℕ)
    (hp : ∀ k ≤ n, Periodic (J k) a)
    (hd : ∀ k ≤ n, ∀ x, HasDerivAt (J k) (J (k+1) x) x)
    (ho : Osc a C (J (n+1))) (x : ℝ) : ‖J 1 x‖ ≤ C * a ^ n := by
  induction n generalizing J x with
  | zero =>
    simpa using periodic_derivative ha (hp 0 le_rfl) (hd 0 le_rfl) ho x
  | succ n ih =>
    have hb (y : ℝ) : ‖J 2 y‖ ≤ C * a ^ n :=
      ih (J := fun k => J (k+1)) (fun k hk => hp (k+1) (Nat.succ_le_succ hk))
        (fun k hk => hd (k+1) (Nat.succ_le_succ hk)) ho y
    rw [pow_succ, ← mul_assoc]
    exact periodic_derivative ha (hp 0 (Nat.zero_le _)) (hd 0 (Nat.zero_le _))
      (oscillation_from_derivative (hd 1 (Nat.succ_pos _)) hb) x

/-- The bound controls both a lifted difference and the full oscillation. -/
theorem jet_difference (ha : 0 < a) (n : ℕ)
    (hp : ∀ k ≤ n, Periodic (J k) a)
    (hd : ∀ k ≤ n, ∀ x, HasDerivAt (J k) (J (k+1) x) x)
    (ho : Osc a C (J (n+1))) (x y : ℝ) :
    ‖J 0 y - J 0 x‖ ≤ C * a ^ n * min |y - x| a := by
  have hb := jet_slope ha n hp hd ho
  have hD := hd 0 (Nat.zero_le _)
  have hC : 0 ≤ C * a ^ n := (norm_nonneg _).trans (hb x)
  rw [mul_min_of_nonneg _ _ hC]
  exact le_min (line_lipschitz hD hb x y)
    (bounded_periodic_difference ha (hp 0 (Nat.zero_le _))
      (oscillation_from_derivative hD hb) x y)

/-- For five classical derivatives, take the oscillation of the fourth. -/
theorem five_derivatives (ha : 0 < a) (hp : ∀ k ≤ 3, Periodic (J k) a)
    (hd : ∀ k ≤ 4, ∀ x, HasDerivAt (J k) (J (k+1) x) x)
    (hb : ∀ x, ‖J 5 x‖ ≤ C) (x y : ℝ) :
    ‖J 0 y - J 0 x‖ ≤ C * a ^ 4 * min |y - x| a := by
  rw [show C * a ^ 4 = C * a * a ^ 3 by ring]
  exact jet_difference ha 3 hp (fun k hk => hd k (by omega))
    (oscillation_from_derivative (hd 4 le_rfl) hb) x y

end ScalarCentering

#print axioms ScalarCentering.jet_slope
#print axioms ScalarCentering.jet_difference
#print axioms ScalarCentering.five_derivatives
