import MinorOverlap

/-! # Real irreducible factors of a single squared singular value

Evaluation at one fixes the scalar of each divisor. For a positive
constant term the polynomial has no real zero, so a nonconstant divisor
has degree at least two. A zero constant term gives a square of X.
-/

namespace Paper.Occupied
open Polynomial

private theorem normalized_factor_eq {p q : Polynomial ℝ} (hd : q ∣ p)
    (hp : p.eval 1 = 1) (hq : q.eval 1 = 1) (hdeg : p.natDegree ≤ q.natDegree) :
    q = p := by
  obtain ⟨t, ht⟩ := hd
  rw [ht, eval_mul, hq, one_mul] at hp
  have hq0 : q ≠ 0 := by
    intro he
    simp [he] at hq
  have ht0 : t ≠ 0 := by
    intro he
    simp [he] at hp
  rw [ht, natDegree_mul hq0 ht0] at hdeg
  have hc := eq_C_of_natDegree_eq_zero (show t.natDegree = 0 by omega)
  rw [hc, eval_C] at hp
  rw [ht, hc, hp, map_one, mul_one]

theorem mass_factor_eq {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    {q : Polynomial ℝ} (hq : Irreducible q)
    (hd : q ∣ C a + C (1-a)*X^2) (h1 : q.eval 1 = 1) :
    q = X ∨ q = C a + C (1-a)*X^2 := by
  have hdeg := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hq)
  rcases ha.eq_or_lt with h | h
  · subst a
    have hx : q ∣ X^2 := by simpa using hd
    left
    exact normalized_factor_eq (hq.prime.dvd_of_dvd_pow hx) (by simp) h1
      (by rw [natDegree_X]; exact hdeg)
  right
  have hne : q.natDegree ≠ 1 := by
    intro hi
    obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one (p:=q)
      (by rw [degree_eq_natDegree hq.ne_zero, hi]; rfl)
    have hz := eval_eq_zero_of_dvd_of_eval_eq_zero hd hx
    rw [eval_add, eval_mul, eval_C, eval_C, eval_pow, eval_X] at hz
    exact (add_pos_of_pos_of_nonneg h
      (mul_nonneg (sub_nonneg.mpr ha1) (sq_nonneg x))).ne' hz
  refine normalized_factor_eq hd (by simp) h1 ?_
  exact (natDegree_add_le_of_degree_le (by simp) (natDegree_C_mul_X_pow_le _ 2)).trans
    (by omega)

theorem mass_factor {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    {q : Polynomial ℝ} (hq : Irreducible q)
    (hd : q ∣ C a + C (1-a)*X^2) (h1 : q.eval 1 = 1) :
    ∀ j, 0 ≤ q.coeff j := by
  intro j
  rcases mass_factor_eq ha ha1 hq hd h1 with h | h
  · rw [h, coeff_X]
    split <;> simp
  rw [h, coeff_add, coeff_C, coeff_C_mul_X_pow]
  exact add_nonneg (ite_nonneg ha le_rfl) (ite_nonneg (sub_nonneg.mpr ha1) le_rfl)

end Paper.Occupied
