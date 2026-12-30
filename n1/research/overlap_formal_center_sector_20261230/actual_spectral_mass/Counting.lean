import Power

/-! Real endpoint counts and nonreal quartets. The eigenvalue 1 contributes
to dimension but drops out of the degree of the mass polynomial. -/
set_option autoImplicit false
noncomputable section
open Polynomial
namespace Actual1655.Spectral

variable {I : Type} [Fintype I]

theorem spectral_count (z : I → ℂ) (hcir : ∀ i, (z i).re = Complex.normSq (z i))
    (hconj : ∀ a, multiplicity z (star a) = multiplicity z a) :
    Fintype.card I = multiplicity z 0 + multiplicity z 1 +
      2 * ∑ a ∈ upper z, multiplicity z a := by
  have h := congrArg Multiplicative.toAdd
    (regroup z hcir hconj (fun _ => Multiplicative.ofAdd (1 : ℕ)))
  simpa [toAdd_prod, toAdd_pow, toAdd_mul, add_assoc, Finset.mul_sum, Nat.mul_comm] using h

theorem spectral_quartets (z : I → ℂ) (hcir : ∀ i, (z i).re = Complex.normSq (z i))
    (heven : ∀ a, Even (multiplicity z a))
    (hconj : ∀ a, multiplicity z (star a) = multiplicity z a) :
    Fintype.card I = multiplicity z 0 + multiplicity z 1 +
      4 * ∑ a ∈ upper z, multiplicity z a / 2 := by
  rw [spectral_count z hcir hconj, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := Nat.div_mul_cancel (even_iff_two_dvd.mp (heven a))
  omega

theorem spectral_half_count (z : I → ℂ) (hcir : ∀ i, (z i).re = Complex.normSq (z i))
    (heven : ∀ a, Even (multiplicity z a))
    (hconj : ∀ a, multiplicity z (star a) = multiplicity z a) :
    Fintype.card I / 2 = multiplicity z 0 / 2 + multiplicity z 1 / 2 +
      2 * ∑ a ∈ upper z, multiplicity z a / 2 := by
  have half (a : ℂ) : multiplicity z a / 2 * 2 = multiplicity z a :=
    Nat.div_mul_cancel (even_iff_two_dvd.mp (heven a))
  apply Nat.div_eq_of_eq_mul_left (by decide : 0 < 2)
  rw [spectral_count z hcir hconj, add_mul, add_mul, half, half, mul_assoc, Finset.sum_mul]
  simp only [half]

theorem spectral_degree (z : I → ℂ) (hcir : ∀ i, (z i).re = Complex.normSq (z i)) :
    (spectralPoly z).natDegree = multiplicity z 0 / 2 +
      2 * ∑ a ∈ upper z, multiplicity z a / 2 := by
  let p (a : ℂ) := C (q a : ℂ) + C (1 - (q a : ℂ)) * X^2
  have deg (a : ℂ) (ha : a ∈ upper z) : (p a).natDegree = 2 := by
    have h : 1 - (q a : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
      exact (sub_pos.mpr (upper_q z hcir ha).2).ne'
    dsimp only [p]
    rw [natDegree_C_add, natDegree_C_mul_X_pow _ _ h]
  have nz (a : ℂ) (ha : a ∈ upper z) : p a ^ (multiplicity z a / 2) ≠ 0 := by
    apply pow_ne_zero
    intro h
    have d := deg a ha
    simp [h] at d
  change (X ^ (multiplicity z 0 / 2) *
    ∏ a ∈ upper z, p a ^ (multiplicity z a / 2)).natDegree = _
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (Finset.prod_ne_zero_iff.mpr nz),
    natDegree_X_pow, natDegree_prod _ _ nz, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a ha => by rw [natDegree_pow, deg a ha, Nat.mul_comm]

theorem spectral_degree_eq (z : I → ℂ) (hcir : ∀ i, (z i).re = Complex.normSq (z i))
    (heven : ∀ a, Even (multiplicity z a))
    (hconj : ∀ a, multiplicity z (star a) = multiplicity z a) :
    (spectralPoly z).natDegree = Fintype.card I / 2 - multiplicity z 1 / 2 := by
  rw [spectral_degree z hcir, spectral_half_count z hcir heven hconj]
  omega

theorem paired_degree_lower (z : I → ℂ) (hcir : ∀ i, (z i).re = Complex.normSq (z i))
    (m : ℝ) (hm : 0 ≤ m) (h1 : m ≤ 1) :
    m ^ (spectralPoly z).natDegree ≤ (paired z (m : ℂ)).re := by
  rw [spectral_degree z hcir, pow_add, pow_mul, ← Finset.prod_pow_eq_pow_sum,
    paired_real, Complex.ofReal_re]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hm _)
  refine Finset.prod_le_prod (fun _ _ => pow_nonneg (sq_nonneg m) _) ?_
  intro a ha
  apply pow_le_pow_left₀ (sq_nonneg m)
  have h := mul_nonneg (upper_q z hcir ha).1.le
    (sub_nonneg.mpr (pow_le_one₀ (n := 2) hm h1))
  nlinarith

theorem paired_lower (z : I → ℂ) (hcir : ∀ i, (z i).re = Complex.normSq (z i))
    (heven : ∀ a, Even (multiplicity z a))
    (hconj : ∀ a, multiplicity z (star a) = multiplicity z a)
    (m : ℝ) (hm : 0 ≤ m) (h1 : m ≤ 1) :
    m ^ (Fintype.card I / 2) ≤ (paired z (m : ℂ)).re := by
  have h : (spectralPoly z).natDegree ≤ Fintype.card I / 2 := by
    rw [spectral_degree_eq z hcir heven hconj]
    exact Nat.sub_le _ _
  exact (pow_le_pow_of_le_one hm h1 h).trans (paired_degree_lower z hcir m hm h1)

theorem paired_order_upper (z : I → ℂ) (hcir : ∀ i, (z i).re = Complex.normSq (z i))
    (m : ℝ) (hm : 0 ≤ m) (h1 : m ≤ 1) :
    (paired z (m : ℂ)).re ≤ m ^ (multiplicity z 0 / 2) := by
  rw [paired_real, Complex.ofReal_re]
  apply mul_le_of_le_one_right (pow_nonneg hm _)
  have h (a : ℂ) (ha : a ∈ upper z) : 0 ≤ q a + (1 - q a) * m^2 ∧
      q a + (1 - q a) * m^2 ≤ 1 := by
    obtain ⟨hl,hr⟩ := upper_q z hcir ha
    have hs := sub_nonneg.mpr hr.le
    exact ⟨add_nonneg hl.le (mul_nonneg hs (sq_nonneg _)),
      by nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=2) hm h1) hs]⟩
  exact Finset.prod_le_one (fun a ha => pow_nonneg (h a ha).1 _)
    (fun a ha => pow_le_one₀ (h a ha).1 (h a ha).2)

#print axioms spectral_count
#print axioms spectral_quartets
#print axioms spectral_half_count
#print axioms spectral_degree
#print axioms spectral_degree_eq
#print axioms paired_degree_lower
#print axioms paired_lower
#print axioms paired_order_upper
end Actual1655.Spectral
