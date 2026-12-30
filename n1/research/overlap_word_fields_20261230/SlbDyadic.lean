import OsSpaceClaim

/-! Remove a word-dependent prefactor by dyadic iteration, even if it
controls only the tail. The zero growth rate is included. -/
noncomputable section
open Filter Topology
namespace SlabFields

theorem dyadic_unit (f : ℕ → ℝ) {a : ℝ} (p : 0 ≤ a)
    (b : ∃ C, ∀ᶠ j in atTop, f j ≤ C) (e : ∀ j, f j ^ 2 ≤ a * f (j+1)) :
    f 0 ≤ a := by
  obtain ⟨C,b⟩ := b
  rcases p.eq_or_lt with rfl|p
  · have h := e 0
    rw [zero_mul] at h
    nlinarith
  by_contra! h
  let δ := f 0 - a
  have d : 0 < δ := sub_pos.mpr h
  have l (j : ℕ) : a + (j+1:ℕ) * δ ≤ f j := by
    induction j with
    | zero => simp [δ]
    | succ j ih =>
      have z : 0 ≤ (j : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) d.le
      have q : 2*f j - a ≤ f (j+1) := by
        apply le_of_mul_le_mul_left _ p
        nlinarith [e j,sq_nonneg (f j - a)]
      push_cast at ih ⊢
      linarith
  obtain ⟨m,t⟩ := exists_nat_gt ((C-a)/δ)
  obtain ⟨j,hj,jm⟩ := (b.and (eventually_ge_atTop m)).exists
  have w := (div_lt_iff₀ d).mp (t.trans_le (Nat.cast_le.mpr jm))
  have u := l j
  push_cast at u
  linarith

theorem dyadic (f : ℕ → ℝ) {a r : ℝ} (p : 0 ≤ a) (q : 0 ≤ r)
    (b : ∃ C : ℝ, ∀ᶠ j in atTop, f j ≤ C * r^(2^j : ℕ))
    (e : ∀ j, f j ^ 2 ≤ a * f (j+1)) : f 0 ≤ a * r := by
  obtain ⟨C,b⟩ := b
  rcases q.eq_or_lt with rfl|q
  · have back (n : ℕ) (h : f n ≤ 0) : f 0 ≤ 0 := by
      induction n with
      | zero => exact h
      | succ n ih =>
        apply ih
        have k := (e n).trans (mul_nonpos_of_nonneg_of_nonpos p h)
        nlinarith
    obtain ⟨j,h⟩ := b.exists
    rw [zero_pow (by positivity : (2^j : ℕ) ≠ 0),mul_zero] at h
    rw [mul_zero]
    exact back j h
  let g := fun j : ℕ => f j / r ^ (2^j : ℕ)
  have c : ∀ᶠ j in atTop, g j ≤ C := b.mono fun _ h => (div_le_iff₀ (by positivity)).mpr h
  have k (j : ℕ) : g j ^ 2 ≤ a * g (j+1) := by
    unfold g
    rw [div_pow, ← pow_mul, ← pow_succ, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (e j) (by positivity)
  have h := dyadic_unit g p ⟨C,c⟩ k
  simpa only [pow_zero,pow_one] using (div_le_iff₀ (by positivity : 0 < r^(2^0:ℕ))).mp h

#print axioms SlabFields.dyadic_unit
#print axioms SlabFields.dyadic
end SlabFields
